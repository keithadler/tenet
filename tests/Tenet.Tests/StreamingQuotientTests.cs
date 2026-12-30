using Tenet.Export;
using Xunit;

namespace Tenet.Tests;

/// <summary>
/// The command line checks an export by streaming it: every declaration is installed unchecked as it is read, and
/// workers check them afterwards. The Lean Kernel Arena runs it that way, with four jobs. Three of the arena's
/// bad-prelude files got through that path in 0.12.1, so they are checked here as the arena checks them.
/// </summary>
public sealed class StreamingQuotientTests
{
    private static CheckResult Stream(string file, int jobs)
    {
        var dir = new DirectoryInfo(AppContext.BaseDirectory);
        while (dir is not null && !Directory.Exists(Path.Combine(dir.FullName, "tests", "fixtures", "invalid")))
        {
            dir = dir.Parent;
        }
        Assert.NotNull(dir);
        using FileStream s = File.OpenRead(Path.Combine(dir.FullName, "tests", "fixtures", "invalid", file));
        return ExportChecker.CheckStreaming(s, new CheckOptions { Jobs = jobs });
    }

    private static string[] Failed(CheckResult r) =>
        r.Failures.Select(f => f.Name.ToString()).OrderBy(x => x, StringComparer.Ordinal).ToArray();

    [Theory]
    [InlineData(1)]
    [InlineData(4)]
    public void AQuotientConstructorNextToAnOrdinaryQuotIsRejected(int jobs)
    {
        CheckResult r = Stream("arena-forged-quot-def-prereq.ndjson", jobs);
        Assert.False(r.Success);
        Assert.Equal(["Quot.mk"], Failed(r));
        Assert.Contains("'Quot' is declared as def", Assert.Single(r.Failures).Message, StringComparison.Ordinal);
    }

    [Theory]
    [InlineData(1)]
    [InlineData(4)]
    public void AQuotientWhoseConstructorIsAnAxiomIsRejected(int jobs)
    {
        CheckResult r = Stream("arena-forged-quot-mk-axiom-prereq.ndjson", jobs);
        Assert.False(r.Success);
        // Quot.ind refers to Quot.mk, so the axiom is always installed by the time Quot.ind is checked, and Quot.ind fails.
        // Quot, declared before the axiom, fails too when a worker gets to it after the axiom is read; that is timing.
        Assert.Contains("Quot.ind", Failed(r));
        Assert.Subset(new HashSet<string> { "Quot", "Quot.ind" }, Failed(r).ToHashSet());
        Assert.All(r.Failures, f => Assert.Contains("'Quot.mk' is declared as axiom", f.Message, StringComparison.Ordinal));
    }

    [Theory]
    [InlineData(1)]
    [InlineData(4)]
    public void ALiteralOfANatThatIsAPropositionIsRejected(int jobs)
    {
        CheckResult r = Stream("arena-nat-in-prop-lit.ndjson", jobs);
        Assert.False(r.Success);
        Assert.Equal(["k"], Failed(r));
    }
}
