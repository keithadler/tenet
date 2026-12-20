using System.Buffers.Binary;
using System.Text;
using Tenet.Export;
using Tenet.Kernel;
using Tenet.Olean;
using Xunit;

namespace Tenet.Tests;

/// <summary>
/// Lean 4.38.0-rc1 has inductive types declare what they may do, reads string literals as UTF-8 bytes, decides universe
/// levels completely, and writes both file formats differently. The exports in tests/fixtures/flags438 were written by
/// it, and its kernel gives the verdicts asserted here.
/// </summary>
public class Flags438Tests
{
    private static string Fixture(string name) => Path.Combine(AppContext.BaseDirectory, "fixtures", "flags438", name);

    private static string[] Failed(CheckResult r) => r.Failures.Select(f => f.Name.ToString()).Order(StringComparer.Ordinal).ToArray();

    private static T WithFile<T>(byte[] content, string extension, Func<string, T> f)
    {
        string tmp = Path.Combine(Path.GetTempPath(), $"tenet-438-{Guid.NewGuid():N}{extension}");
        try
        {
            File.WriteAllBytes(tmp, content);
            return f(tmp);
        }
        finally
        {
            File.Delete(tmp);
        }
    }

    private static CheckResult CheckText(string text) =>
        WithFile(Encoding.UTF8.GetBytes(text), ".ndjson", p => ExportChecker.Check(NdjsonReader.ReadFile(p), new CheckOptions { Jobs = 1 }));

    private static string ReplaceOnce(string text, string old, string with)
    {
        int at = text.IndexOf(old, StringComparison.Ordinal);
        Assert.True(at >= 0, "not in the fixture: " + old);
        return text[..at] + with + text[(at + old.Length)..];
    }

    // ---- versions

    [Theory]
    [InlineData("4.38.0", true)]
    [InlineData("v4.38.0-rc1", true)]
    [InlineData("4.39.0", true)]
    [InlineData("5.0.0", true)]
    [InlineData("4.38.0-nightly-2026-12-13", true)]
    [InlineData("4.38.0-nightly-2026-12-12", false)]
    [InlineData("4.37.1", false)]
    [InlineData("4.12.0", false)]
    [InlineData("garbage", false)]
    [InlineData(null, false)]
    public void TheVersionDecidesWhichRulesTheReferenceKernelHas(string? version, bool has) =>
        Assert.Equal(has, LeanVersion.KernelHasFlags438(version));

    [Theory]
    [InlineData("4.38.0-rc1", true, false)]
    [InlineData("4.37.1", false, false)]
    [InlineData("4.38.0", false, true)]
    [InlineData("4.37.1", true, true)]
    [InlineData("garbage", true, false)]
    [InlineData("garbage", false, false)]
    public void AFormatThatDoesNotGoWithTheVersionIsAMismatch(string version, bool declaresFlags, bool mismatch) =>
        Assert.Equal(mismatch, LeanVersion.FlagsMismatch(version, declaresFlags) is not null);

    /// <summary>A file that names Lean 4.38 without the features 4.38 declares cannot be checked by its own rules.</summary>
    [Theory]
    [InlineData("eta437/eta437.ndjson", "\"version\":\"4.37.0-rc1\"}}}", "\"version\":\"4.38.0\"}}}")]
    public void AnExportFrom438WithoutTheFeaturesIsDeclined(string file, string version, string claim)
    {
        string text = ReplaceOnce(File.ReadAllText(Path.Combine(AppContext.BaseDirectory, "fixtures", file)), version, claim);
        var ex = Assert.Throws<ExportFormatException>(() => CheckText(text));
        Assert.True(ex.UnsupportedFormat, ex.Message);
    }

    /// <summary>
    /// The other way round is checked, by the 4.38 rules: the format carries everything they need, and the arena's
    /// hand-written tests are format 3.2 files that still name Lean 4.36.
    /// </summary>
    [Theory]
    [InlineData("flags438/flags438.ndjson", "\"version\":\"4.38.0-rc1\"}}}", "\"version\":\"4.36.0\"}}}")]
    public void AnExportWithTheFeaturesIsCheckedWhateverLeanItNames(string file, string version, string claim)
    {
        string text = ReplaceOnce(File.ReadAllText(Path.Combine(AppContext.BaseDirectory, "fixtures", file)), version, claim);
        CheckResult r = CheckText(text);
        Assert.Null(r.ReadError);
        Assert.Empty(Failed(r));
        Assert.True(r.Environment.Flags438);
    }

    // ---- what Lean 4.38 wrote

    [Theory]
    [InlineData(1)]
    [InlineData(4)]
    public void WhatLean438WroteIsAccepted(int jobs)
    {
        CheckResult r = ExportChecker.Check(NdjsonReader.ReadFile(Fixture("flags438.ndjson")), new CheckOptions { Jobs = jobs });
        Assert.Empty(Failed(r));
        Assert.Equal(343, r.Checked);
        Assert.Empty(r.Environment.UnvalidatedPrimitives());
    }

    /// <summary>One feature of one type claimed or denied against the export. The reference kernel refuses each, for the reason given.</summary>
    [Theory]
    [InlineData("Enum", "isImpredicative", "must always live in Prop")]
    [InlineData("Enum", "isK", "does not always live in Prop")]
    [InlineData("Enum", "hasProjections", "exactly one constructor")]
    [InlineData("Enum", "hasEta", "eta with no projections")]
    [InlineData("Enum", "hasLargeElim", "universe parameters")]
    [InlineData("Rose", "hasEta", "it is recursive")]
    [InlineData("Rose", "isK", "mutual types cannot be K-like")]
    [InlineData("Ex", "isImpredicative", "too big")]
    [InlineData("Ex", "isK", "its constructor has fields")]
    [InlineData("Ex", "hasProjections", "it is impredicative")]
    [InlineData("Ex", "hasLargeElim", "impredicative types only eliminate to Prop")]
    [InlineData("Both", "hasEta", "neither eta nor rule K")]
    [InlineData("Even", "isImpredicative", "same impredicativity tag")]
    [InlineData("Even", "hasLargeElim", "same large elimination tag")]
    public void AFeatureATypeDoesNotHaveIsRefused(string type, string flag, string reason)
    {
        string[] lines = File.ReadAllLines(Fixture("flags438.ndjson"));
        int name = IndexOfName(lines, type);
        int at = Array.FindIndex(lines, l => l.StartsWith("{\"inductive\"", StringComparison.Ordinal) && l.Contains($"\"types\":[{{\"all\":[{name}", StringComparison.Ordinal));
        Assert.True(at >= 0, type);
        string types = lines[at][lines[at].IndexOf("\"types\":", StringComparison.Ordinal)..];
        bool was = types.IndexOf($"\"{flag}\":true", StringComparison.Ordinal) is int t && t >= 0
            && (types.IndexOf($"\"{flag}\":false", StringComparison.Ordinal) is int f && (f < 0 || t < f));
        string flipped = ReplaceOnce(types, $"\"{flag}\":{(was ? "true" : "false")}", $"\"{flag}\":{(was ? "false" : "true")}");
        lines[at] = lines[at].Replace(types, flipped, StringComparison.Ordinal);

        CheckFailure fail = Assert.Single(CheckText(string.Join('\n', lines)).Failures, x => x.Name.ToString() == "Flags438." + type);
        Assert.Contains(reason, fail.Message, StringComparison.Ordinal);
        Assert.False(fail.Unsupported);
    }

    private static int IndexOfName(string[] lines, string last)
    {
        string suffix = $"\"str\":\"{last}\"}}}}";
        string ns = lines.Single(l => l.EndsWith("\"str\":{\"pre\":0,\"str\":\"Flags438\"}}", StringComparison.Ordinal));
        string line = lines.Single(l => l.Contains($"\"pre\":{Number(ns)},", StringComparison.Ordinal) && l.EndsWith(suffix, StringComparison.Ordinal));
        return Number(line);

        static int Number(string l) => int.Parse(l["{\"in\":".Length..l.IndexOf(',', StringComparison.Ordinal)], System.Globalization.CultureInfo.InvariantCulture);
    }

    [Fact]
    public void AnInductiveTypeWithoutItsFlagsIsMalformed()
    {
        string text = File.ReadAllText(Fixture("flags438.ndjson"));
        var ex = Assert.Throws<ExportFormatException>(() => CheckText(ReplaceOnce(text, "\"hasLargeElim\":true,", "")));
        Assert.Contains("hasLargeElim", ex.Message, StringComparison.Ordinal);
    }

    [Theory]
    [InlineData("\"007f80f\"")]
    [InlineData("\"007f80fg\"")]
    [InlineData("12")]
    [InlineData("\"007F80FF\"")]   // uppercase: one spelling for each byte array, as Lean reads it
    public void AByteArrayLiteralThatIsNotHexIsMalformed(string value)
    {
        string text = File.ReadAllText(Fixture("flags438.ndjson"));
        var ex = Assert.Throws<ExportFormatException>(() => CheckText(ReplaceOnce(text, "\"byteArrayVal\":\"007f80ff\"", "\"byteArrayVal\":" + value)));
        Assert.Contains("byteArrayVal", ex.Message, StringComparison.Ordinal);
    }

    [Fact]
    public void TheKernelRefusesFlagsThatDoNotGoWithItsRules()
    {
        var plain = new InductiveType(Name.Of("T"), Expr.Sort(Level.One), []);
        InductiveType flagged = plain with { Flags = new InductiveFlags(false, false, false, false, true) };
        static Tenet.Kernel.Environment Env(string version, bool flags)
        {
            var env = new Tenet.Kernel.Environment();
            env.UseRulesOf(version, flags);
            return env;
        }
        Env("4.38.0", true).Add(new InductiveDecl([], 0, [flagged], false));
        Env("4.37.1", false).Add(new InductiveDecl([], 0, [plain], false));
        Assert.Throws<KernelException>(() => Env("4.38.0", true).Add(new InductiveDecl([], 0, [plain], false)));
        Assert.Throws<KernelException>(() => Env("4.37.1", false).Add(new InductiveDecl([], 0, [flagged], false)));
    }

    // ---- .olean format 5

    private static Expr ValueIn(byte[] olean, string name) => WithFile(olean, ".olean", p =>
    {
        using var m = new OleanModule(p);
        return ((DefinitionInfo)m.DecodeAll().Single(c => c.Name.Equals(Name.Of(name)))).Value!;
    });

    private static readonly System.Numerics.BigInteger TwoTo63 = System.Numerics.BigInteger.One << 63;
    private static readonly System.Numerics.BigInteger ThreeDigits = (System.Numerics.BigInteger.One << 128) + 0x0102030405060708;

    [Fact]
    public void NumbersAndBytesOfFormat5AreRead()
    {
        byte[] b = File.ReadAllBytes(Fixture("Literals.olean"));
        Assert.Equal(Expr.NatLit(TwoTo63 - 1), ValueIn(b, "small"));
        Assert.Equal(Expr.NatLit(TwoTo63), ValueIn(b, "oneDigit"));
        Assert.Equal(Expr.NatLit(ThreeDigits), ValueIn(b, "threeDigits"));
        Assert.Equal(Expr.ByteArrayLit([1, 2, 3]), ValueIn(b, "bytes"));
    }

    /// <summary>Where the byte array object holding these bytes starts: header, size and capacity come before them.</summary>
    private static int ObjectHolding(byte[] file, byte[] data)
    {
        int at = file.AsSpan().IndexOf([.. U64(data.Length), .. U64(data.Length), .. data]) - 8;
        Assert.True(at > 0 && file[at + 7] == 248, "no such byte array in the fixture");
        return at;
    }

    private static byte[] U64(long x)
    {
        var r = new byte[8];
        BinaryPrimitives.WriteInt64LittleEndian(r, x);
        return r;
    }

    private static byte[] Digits(params ulong[] ds) => ds.SelectMany(d => U64(unchecked((long)d))).ToArray();

    [Theory]
    [InlineData("size not a multiple of 8", 8, 23)]
    [InlineData("no digits", 8, 0)]
    [InlineData("size past the capacity", 8, 32)]
    [InlineData("size past the end of the file", 8, 1L << 20, 1L << 20)]
    [InlineData("size past any number Tenet reads", 8, 1L << 40, 1L << 40)]
    [InlineData("size that is negative as a signed number", 8, -8L, -8L)]
    [InlineData("leading digit zero", 40, 0)]
    public void ABigNumberThatLeanWouldNotWriteIsRefused(string what, int offset, long value, long? next = null)
    {
        byte[] b = File.ReadAllBytes(Fixture("Literals.olean"));
        int at = ObjectHolding(b, Digits(0x0102030405060708, 0, 1));
        U64(value).CopyTo(b, at + offset);
        if (next is long n)
        {
            U64(n).CopyTo(b, at + offset + 8);
        }
        OleanFormatException ex = Assert.Throws<OleanFormatException>(() => ValueIn(b, "threeDigits"));
        Assert.False(string.IsNullOrEmpty(ex.Message), what);
    }

    [Fact]
    public void ANumberSmallEnoughForThePointerIsNotABigNumber()
    {
        byte[] b = File.ReadAllBytes(Fixture("Literals.olean"));
        int at = ObjectHolding(b, Digits(1UL << 63));
        U64((1L << 62) + 5).CopyTo(b, at + 24);
        Assert.Throws<OleanFormatException>(() => ValueIn(b, "oneDigit"));
    }

    [Theory]
    [InlineData(6, 2)]     // elements of two bytes
    [InlineData(6, 0)]
    [InlineData(7, 250)]   // a GMP integer, which format 5 no longer has
    [InlineData(7, 246)]   // an array of objects
    [InlineData(7, 249)]   // a string
    public void AnObjectOfAnotherKindIsNotANumber(int offset, byte value)
    {
        byte[] b = File.ReadAllBytes(Fixture("Literals.olean"));
        b[ObjectHolding(b, Digits(0x0102030405060708, 0, 1)) + offset] = value;
        Assert.Throws<OleanFormatException>(() => ValueIn(b, "threeDigits"));
        b = File.ReadAllBytes(Fixture("Literals.olean"));
        b[ObjectHolding(b, [1, 2, 3]) + offset] = value;
        Assert.Throws<OleanFormatException>(() => ValueIn(b, "bytes"));
    }

    [Theory]
    [InlineData(4)]
    [InlineData(6)]
    public void TheNewObjectsBelongToFormat5Only(byte version)
    {
        byte[] b = File.ReadAllBytes(Fixture("Literals.olean"));
        Assert.Equal((byte)5, b[5]);
        b[5] = version;
        Assert.Throws<OleanFormatException>(() => ValueIn(b, "threeDigits"));
        Assert.Throws<OleanFormatException>(() => ValueIn(b, "bytes"));
    }

    [Fact]
    public void DamagedFormat5FilesFailCleanly()
    {
        byte[] good = File.ReadAllBytes(Fixture("Literals.olean"));
        var rng = new Random(438);
        int refused = 0;
        for (int it = 0; it < 2000; it++)
        {
            byte[] b = (byte[])good.Clone();
            for (int k = rng.Next(1, 4); k > 0; k--)
            {
                b[rng.Next(b.Length)] = (byte)rng.Next(256);
            }
            refused += WithFile(b, ".olean", p =>
            {
                try
                {
                    using var m = new OleanModule(p);
                    _ = m.DecodeAll().Count();
                    return 0;
                }
                catch (OleanFormatException)
                {
                    return 1;
                }
            });
        }
        Assert.True(refused > 100, $"{refused} refused");
    }

    // ---- universe levels

    private static readonly Name[] Params = [Name.Of("u"), Name.Of("v"), Name.Of("w")];

    private static Level RandomLevel(Random rng, int depth) => (depth == 0 ? rng.Next(2) : rng.Next(6)) switch
    {
        0 => Level.Zero,
        1 => Level.Param(Params[rng.Next(3)]),
        2 => Level.Succ(RandomLevel(rng, depth - 1)),
        3 => Level.MaxRaw(RandomLevel(rng, depth - 1), RandomLevel(rng, depth - 1)),
        _ => Level.IMaxRaw(RandomLevel(rng, depth - 1), RandomLevel(rng, depth - 1)),
    };

    private static int Value(Level l, int[] at) => l switch
    {
        SuccLevel s => Value(s.Of, at) + 1,
        MaxLevel m => Math.Max(Value(m.Lhs, at), Value(m.Rhs, at)),
        IMaxLevel m => Value(m.Rhs, at) is int r && r == 0 ? 0 : Math.Max(Value(m.Lhs, at), Value(m.Rhs, at)),
        ParamLevel p => at[Array.IndexOf(Params, p.Name)],
        _ => 0,
    };

    /// <summary>
    /// Against evaluation. The levels have at most five successors, so values of 0, 1 and one far larger than that tell
    /// any two apart that differ at all, as do they for one being below the other.
    /// </summary>
    [Fact]
    public void LevelsAreComparedCompletely()
    {
        int[] values = [0, 1, 50];
        int[][] points = (from a in values from b in values from c in values select new[] { a, b, c }).ToArray();
        var rng = new Random(4380);
        int equal = 0, geq = 0, beyondTheOldRules = 0;
        for (int it = 0; it < 40000; it++)
        {
            Level x = RandomLevel(rng, 1 + rng.Next(4)), y = RandomLevel(rng, 1 + rng.Next(4));
            bool isGeq = points.All(p => Value(x, p) >= Value(y, p));
            bool isEqual = points.All(p => Value(x, p) == Value(y, p));
            Assert.True(isGeq == Level.IsGeqComplete(x, y), $"{x} >= {y} should be {isGeq}");
            Assert.True(isEqual == Level.IsEquivComplete(x, y), $"{x} = {y} should be {isEqual}");
            equal += isEqual ? 1 : 0;
            geq += isGeq ? 1 : 0;
            beyondTheOldRules += isEqual && !Level.IsEquiv(x, y) ? 1 : 0;
        }
        Assert.True(equal > 500 && geq > 5000 && beyondTheOldRules > 20, $"{equal} equal, {geq} ordered, {beyondTheOldRules} new");
    }

    [Fact]
    public void ALevelTooLargeToDecideIsNotAccepted()
    {
        Level a = Level.Zero, b = Level.Zero;
        for (int i = 0; i < 40; i++)
        {
            Level p = Level.Param(Name.Of("p" + i)), q = Level.Param(Name.Of("q" + i));
            a = Level.MaxRaw(a, Level.IMaxRaw(q, p));
            b = Level.MaxRaw(Level.IMaxRaw(Level.MaxRaw(q, q), p), b);
        }
        Assert.False(Level.IsGeqComplete(Level.MaxRaw(a, Level.Param(Name.Of("z"))), Level.Succ(b)));
        _ = Level.IsEquivComplete(a, b);   // either answer, but soon
    }

    // ---- nested occurrences

    [Fact]
    public void BinderNamesAndKindsCountOnlyWhereAsked()
    {
        Expr prop = Expr.Prop;
        Expr x = Expr.Lam(Name.Of("x"), prop, Expr.BVar(0));
        Expr y = Expr.Lam(Name.Of("y"), prop, Expr.BVar(0));
        Expr implicitX = Expr.Lam(Name.Of("x"), prop, Expr.BVar(0), BinderInfo.Implicit);
        Assert.Equal(x, y);
        Assert.False(ExprOps.EqualWithBinders(x, y));
        Assert.False(ExprOps.EqualWithBinders(Expr.App(x, prop), Expr.App(implicitX, prop)));
        Assert.True(ExprOps.EqualWithBinders(Expr.App(x, prop), Expr.App(Expr.Lam(Name.Of("x"), prop, Expr.BVar(0)), prop)));
    }
}
