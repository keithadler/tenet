using System.Text.RegularExpressions;

namespace Tenet.Kernel;

/// <summary>What the kernel of a given Lean version does, as far as Tenet's verdicts depend on it.</summary>
public static class LeanVersion
{
    private static readonly Regex Shape = new(@"^v?(\d+)\.(\d+)\.(\d+)(?:-(.+))?$", RegexOptions.CultureInvariant);

    /// <summary>
    /// True when Lean's own kernel of this version does not evaluate <c>Lean.reduceBool</c> and <c>Lean.reduceNat</c>.
    /// Lean 4.34 and earlier did (running compiled code); it was removed before 4.35.0-rc1, so from 4.35 on a term such
    /// as <c>Lean.reduceBool b</c> is an ordinary stuck constant application and a proof that needs it is simply a type
    /// mismatch. An unparsable version, or a nightly build, answers false: Tenet then keeps declining those terms
    /// instead of guessing that a kernel it cannot identify rejects them.
    /// </summary>
    public static bool KernelHasNoNativeReduction(string? version)
    {
        if (string.IsNullOrWhiteSpace(version))
        {
            return false;
        }
        Match m = Shape.Match(version.Trim());
        if (!m.Success)
        {
            return false;
        }
        string suffix = m.Groups[4].Value;
        if (suffix.StartsWith("nightly", StringComparison.OrdinalIgnoreCase))
        {
            return false;
        }
        int major = int.Parse(m.Groups[1].Value, System.Globalization.CultureInfo.InvariantCulture);
        int minor = int.Parse(m.Groups[2].Value, System.Globalization.CultureInfo.InvariantCulture);
        return major > 4 || (major == 4 && minor >= 35);
    }

    /// <summary>
    /// True when Lean's own kernel of this version has the definitional-equality changes that first shipped in
    /// 4.37.0-rc1 (lean4#15103, #15371, #15373): proof irrelevance is tried before the first weak head normalization,
    /// a recursor's major premise is not reduced when it is a proof and is eta-expanded for a subsingleton structure
    /// such as <c>And</c>, and structure eta applies to a partially applied constructor. They landed on master on
    /// 2026-10-20, so a 4.37 nightly counts from 2026-10-21 on. An unparsable version answers false, which keeps the
    /// rules every earlier release has.
    /// </summary>
    public static bool KernelHasEta437(string? version)
    {
        if (string.IsNullOrWhiteSpace(version))
        {
            return false;
        }
        Match m = Shape.Match(version.Trim());
        if (!m.Success)
        {
            return false;
        }
        int major = int.Parse(m.Groups[1].Value, System.Globalization.CultureInfo.InvariantCulture);
        int minor = int.Parse(m.Groups[2].Value, System.Globalization.CultureInfo.InvariantCulture);
        if (major != 4 || minor != 37)
        {
            return major > 4 || (major == 4 && minor > 37);
        }
        string suffix = m.Groups[4].Value;
        Match night = Regex.Match(suffix, @"^nightly-(\d{4})-(\d{2})-(\d{2})", RegexOptions.CultureInvariant | RegexOptions.IgnoreCase);
        if (!night.Success)
        {
            return !suffix.StartsWith("nightly", StringComparison.OrdinalIgnoreCase);
        }
        string date = night.Groups[1].Value + night.Groups[2].Value + night.Groups[3].Value;
        return string.CompareOrdinal(date, "20261021") >= 0;
    }

    /// <summary>
    /// True when Lean's own kernel of this version has the rules that first shipped in 4.38.0-rc1. Inductive types
    /// declare their features (impredicative, K, projections, eta, large elimination) and the kernel checks the claims
    /// instead of working them out (lean4#16595, #13851); a string or byte array literal reduces by projection
    /// (#16917); unit-like types and partially applied recursors get more eta (#15372, #15374); universe levels are
    /// compared completely. The last of them landed on master on 2026-12-12, so a 4.38 nightly counts from 2026-12-13
    /// on. An unparsable version answers false; <see cref="FlagsMismatch"/> has what the file format says about it.
    /// </summary>
    public static bool KernelHasFlags438(string? version) => Rules438(version) == true;

    /// <summary>Whether the version has the 4.38 rules, or null when the string does not say.</summary>
    private static bool? Rules438(string? version)
    {
        Match m = Shape.Match((version ?? "").Trim());
        if (!m.Success)
        {
            return null;
        }
        int major = int.Parse(m.Groups[1].Value, System.Globalization.CultureInfo.InvariantCulture);
        int minor = int.Parse(m.Groups[2].Value, System.Globalization.CultureInfo.InvariantCulture);
        if (major != 4 || minor != 38)
        {
            return major > 4 || (major == 4 && minor > 38);
        }
        string suffix = m.Groups[4].Value;
        if (!suffix.StartsWith("nightly", StringComparison.OrdinalIgnoreCase))
        {
            return true;
        }
        Match night = Regex.Match(suffix, @"^nightly-(\d{4})-(\d{2})-(\d{2})", RegexOptions.CultureInvariant | RegexOptions.IgnoreCase);
        return night.Success
            ? string.CompareOrdinal(night.Groups[1].Value + night.Groups[2].Value + night.Groups[3].Value, "20261213") >= 0
            : null;
    }

    /// <summary>
    /// Why a file cannot be checked, when the Lean version it names and its format disagree on whether inductive types
    /// declare their features, or null when they agree. The two sides have to match: without the flags the 4.38 rules
    /// cannot be applied, and with them an earlier kernel is not the one that wrote the file. A 4.38 nightly from before
    /// the rules were complete falls here too. A version that cannot be read is settled by the format.
    /// </summary>
    public static string? FlagsMismatch(string? version, bool declaresFlags) => Rules438(version) switch
    {
        true when !declaresFlags => $"Lean {version} declares the features of every inductive type (since 4.38), and this file's format does not carry them",
        false when declaresFlags => $"this file's format carries the inductive type features Lean has declared since 4.38, but it names Lean {version}, whose kernel rules are not those of a 4.38 release",
        _ => null,
    };
}
