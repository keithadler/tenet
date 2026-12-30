using System.Text;
using Tenet.Export;
using Tenet.Kernel;
using Xunit;
using Environment = Tenet.Kernel.Environment;

namespace Tenet.Tests;

/// <summary>
/// An export that leaves out the library it was written on, checked with that library as a base. Whoever wrote the
/// export is not trusted, so most of this is about what it must not be able to do with the base.
/// </summary>
public class BaseTests
{
    private const string Meta = """{"meta":{"exporter":{"name":"test","version":"1"},"format":{"version":"3.1.0"},"lean":{"githash":"0","version":"4.34.0-rc2"}}}""";

    // def two : Nat := Nat.succ (Nat.succ Nat.zero)
    private const string Two = """
        {"in":1,"str":{"pre":0,"str":"Nat"}}
        {"in":2,"str":{"pre":1,"str":"zero"}}
        {"in":3,"str":{"pre":1,"str":"succ"}}
        {"in":4,"str":{"pre":0,"str":"two"}}
        {"in":5,"str":{"pre":0,"str":"Eq"}}
        {"in":6,"str":{"pre":5,"str":"refl"}}
        {"in":7,"str":{"pre":0,"str":"thm"}}
        {"il":1,"succ":0}
        {"const":{"name":1,"us":[]},"ie":0}
        {"const":{"name":2,"us":[]},"ie":1}
        {"const":{"name":3,"us":[]},"ie":2}
        {"app":{"arg":1,"fn":2},"ie":3}
        {"app":{"arg":3,"fn":2},"ie":4}
        {"def":{"all":[4],"hints":{"regular":1},"levelParams":[],"name":4,"safety":"safe","type":0,"value":4}}
        {"const":{"name":4,"us":[]},"ie":5}
        {"const":{"name":5,"us":[1]},"ie":6}
        {"app":{"arg":0,"fn":6},"ie":7}
        {"app":{"arg":5,"fn":7},"ie":8}
        {"app":{"arg":5,"fn":8},"ie":9}
        {"app":{"arg":1,"fn":8},"ie":10}
        {"const":{"name":6,"us":[1]},"ie":11}
        {"app":{"arg":0,"fn":11},"ie":12}
        {"app":{"arg":5,"fn":12},"ie":13}
        {"const":{"name":7,"us":[]},"ie":14}
        """;

    private static string Theorem(int name, int type, int value) =>
        $$$"""{"thm":{"all":[{{{name}}}],"levelParams":[],"name":{{{name}}},"type":{{{type}}},"value":{{{value}}}}}""";

    private static readonly Lazy<Environment> Library = new(() =>
    {
        var env = new Environment();
        foreach (ExportDecl d in NdjsonReader.ReadFile(Path.Combine(AppContext.BaseDirectory, "fixtures", "Nat.add_succ.ndjson")).Decls)
        {
            ExportChecker.AddUnchecked(env, d);
        }
        return env;
    });

    /// <summary>Check in every mode there is, and require one answer from them.</summary>
    private static List<string> Failures(string body, bool withBase = true, string? only = null)
    {
        byte[] export = Encoding.UTF8.GetBytes(Meta + "\n" + body + "\n");
        CheckOptions Options(int jobs) => new()
        {
            Jobs = jobs,
            WorkerStackMb = 16,
            Base = withBase ? Library.Value.Find : null,
            Only = only is null ? null : [Name.Parse(only)],
        };
        CheckResult[] results =
        [
            ExportChecker.Check(NdjsonReader.Read(new MemoryStream(export)), Options(1)),
            ExportChecker.Check(NdjsonReader.Read(new MemoryStream(export)), Options(2)),
            ExportChecker.CheckStreaming(new MemoryStream(export), Options(1)),
            ExportChecker.CheckStreaming(new MemoryStream(export), Options(4)),
        ];
        Assert.All(results, r => Assert.Null(r.ReadError));
        foreach (CheckResult r in results)
        {
            Assert.Equal(results[0].Failures.Select(f => f.Name).Order(), r.Failures.Select(f => f.Name).Order());
        }
        return results.SelectMany(r => r.Failures).Select(f => f.Message).ToList();
    }

    [Fact]
    public void AProofThatUsesTheBaseIsAccepted() => Assert.Empty(Failures(Two + "\n" + Theorem(7, 9, 13)));

    [Fact]
    public void WithoutTheBaseTheSameProofIsRejected() => Assert.NotEmpty(Failures(Two + "\n" + Theorem(7, 9, 13), withBase: false));

    [Fact]
    public void AFalseStatementIsRejected() => Assert.NotEmpty(Failures(Two + "\n" + Theorem(7, 10, 13)));

    [Fact]
    public void AProofOfItselfIsRejected() => Assert.NotEmpty(Failures(Two + "\n" + Theorem(7, 10, 14)));

    [Fact]
    public void ANameInNeitherIsRejected() =>
        Assert.NotEmpty(Failures(Two.Replace("\"str\":\"refl\"", "\"str\":\"nothing\"", StringComparison.Ordinal) + "\n" + Theorem(7, 9, 13)));

    /// <summary>
    /// Were this allowed, an export could give <c>Nat.zero</c> or <c>False</c> another meaning and prove a statement
    /// that only reads like the one asked for.
    /// </summary>
    [Theory]
    [InlineData(null)]
    [InlineData("thm")]   // Nat.zero is then not among the declarations to check, and must be refused all the same
    public void AConstantOfTheBaseCannotBeDeclaredAgain(string? only)
    {
        // def Nat.zero : Nat := Nat.succ Nat.zero, then two = Nat.zero
        const string redeclare = """{"def":{"all":[2],"hints":"abbrev","levelParams":[],"name":2,"safety":"safe","type":0,"value":3}}""";
        List<string> failures = Failures(Two + "\n" + redeclare + "\n" + Theorem(7, 10, 13), only: only);
        Assert.Contains(failures, m => m.Contains("'Nat.zero' has already been declared in the base", StringComparison.Ordinal));
        Assert.Equal(8, failures.Count);   // both, in each of the four modes: the theorem still means the base's Nat.zero
    }
}
