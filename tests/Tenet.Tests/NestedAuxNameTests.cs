using System.Linq;
using Tenet.Export;
using Xunit;

namespace Tenet.Tests;

/// <summary>
/// lean4#14616: a constructor that names one of the kernel's `_nested` auxiliary types must be rejected.
/// Those types live only in the temporary environment used to eliminate nested inductives, and
/// <c>restore_nested</c> can later give a stored constructor a type in a different universe than it was
/// checked against. The export form is the strongest check an export checker can make here: the full
/// axiom-free <c>False</c> this bug also enables depends on transient in-kernel defeq-cache state that a
/// fresh replay never rebuilds, so it cannot be captured as an export at all
/// (leanprover/lean-kernel-arena#105).
///
/// The reproducer is in the negative corpus (<c>tests/fixtures/invalid/nested-aux-ctor-name.ndjson</c>,
/// with its manifest entry), which <see cref="NegativeCorpusTests"/> already requires to be rejected at
/// exactly its named declarations. This pins the *reason* KNAux is rejected, and pairs it with a control
/// that differs only in the field's name, to show that the reserved `_nested` prefix is what rejects it.
/// </summary>
public class NestedAuxNameTests
{
    private static string FixturesDir()
    {
        for (var dir = new DirectoryInfo(AppContext.BaseDirectory); dir is not null; dir = dir.Parent)
        {
            string p = Path.Combine(dir.FullName, "tests", "fixtures");
            if (Directory.Exists(p))
            {
                return p;
            }
        }
        throw new DirectoryNotFoundException($"tests/fixtures not found above {AppContext.BaseDirectory}");
    }

    private static CheckResult Check(string path) => ExportChecker.Check(NdjsonReader.ReadFile(path));

    [Fact]
    public void KNAuxIsRejectedForNamingAReservedNestedType()
    {
        CheckResult r = Check(Path.Combine(FixturesDir(), "invalid", "nested-aux-ctor-name.ndjson"));

        Assert.Null(r.ReadError);
        Assert.False(r.Success);
        CheckFailure knaux = r.Failures.Single(f => f.Name.ToString() == "KNAux");
        Assert.False(knaux.Unsupported);                       // a rejection, not a declined feature
        Assert.Contains("reserved prefix", knaux.Message);     // and rejected for the #14616 reason
    }

    [Fact]
    public void TheControlWithAnOrdinaryNameIsAccepted()
    {
        CheckResult r = Check(Path.Combine(FixturesDir(), "nested", "nested-aux-ctor-name.control.ndjson"));

        Assert.Null(r.ReadError);
        Assert.True(r.Success,
            "the control differs from invalid/nested-aux-ctor-name.ndjson only in the field's name; if it is "
            + "rejected, the reserved-prefix check is not what rejects the reproducer");
    }
}
