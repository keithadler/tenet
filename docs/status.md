# Status

Updated 2026-09-18.

## What the evidence is, in one place

Tenet is an independent implementation, so the question is never whether it runs but whether its answers can be
trusted. Four kinds of evidence, in descending order of what they are worth.

**A checker that carries a proof agrees with it.** con-leche's `no_False_declaration` is a machine-checked theorem
that it never accepts a file declaring a theorem of type `False`. Across five Mathlib slices, 312,904 distinct
declarations, both checkers accepted every file in full. So Tenet accepted nothing in those corpora that would
have made a proved checker reject. One side of that rests on a proof rather than on having been run a lot, which
no amount of agreement between two tested implementations reaches. It is a statement about those corpora and not
about the kernel: see [testing.md](testing.md) for the four things it does not license.

**It is written down against the reference, rule by rule.** [specification.md](specification.md) gives all 40
rules, the judgment each implements, the method here and the function in Lean's `src/kernel/type_checker.cpp`, so
a reader can audit the correspondence instead of believing it. [divergences.md](divergences.md) names every place
Tenet decides differently on purpose. A test keeps the first complete and the build fails without it.

**It has been attacked, not only fuzzed.** The mutation harness breaks valid exports and has found two real kernel
bugs, both in Tenet. It could not have found either of Tenet's two soundness bugs, which came from files
written to exploit what the checker assumes rather than from damaging valid ones. `HostileTests` covers the whole
trust surface, which is enumerable: every name the kernel hardcodes. See [testing.md](testing.md).

## Auditing Mathlib, not just checking it

Checking Mathlib says its proofs are valid. It says nothing about what they rest on. `tenet audit` answers the
second question over the whole library at once.

Mathlib already guards this: its CI runs `lean4checker`, which catches any additional axiom being introduced,
and its own linter source says so. So the result below is a confirmation from an independent implementation
rather than news, and the only thing it adds is the enumeration: which declarations, and why each is harmless.

```
490,619 declarations defined by Mathlib, in 7,450 modules
  unconditional (nothing beyond propext, Classical.choice, Quot.sound):  490,580  (100.0%)
  resting on an assumption:                                                   39
    lcProof   39 declarations
```

**Mathlib is clean, and independently so.** Every declaration in it rests on nothing beyond Lean's three
standard axioms, except 39
that reach `lcProof`, and those are not a mathematical assumption. Lean's own docstring for it says so:

> Auxiliary unsafe constant used by the Compiler when erasing proofs from code. It may look strange to have an
> axiom that says "every proposition is true", since this is obviously unsound, but the `unsafe` marker ensures
> that the kernel will not let this through into regular proofs.

The six declarations that invoke it directly are auto-generated proof obligations attached to `unsafe`
definitions: `Part.unwrap._proof_1`, `Quot.unquot._proof_1`, and four in `FP`. `Part.unwrap` is literally
`unsafe def unwrap`. They are code-generation artifacts and the `unsafe` marker is what stops them reaching a
real proof.

Tenet sees them at all only because it replays `unsafe` and `partial` declarations as mutual blocks, where
Lean's own `Environment.replay` skips them. So this is a place where being more thorough than the reference
produces a longer list rather than a shorter one, and the right reading of the extra entries is "nothing here".

**The coverage is measured rather than assumed.** `tenet check --rules` counts each of the 40 rules and reports
which a run never reached. Across all of `Init`, 36 of the 39 reachable rules fire, and `Quot.ind` fires once in
64,814 declarations. Passing a large corpus is strong evidence about some rules and almost none about others, and
nothing in a green run distinguishes them.

Asking that question of a real corpus is what turned up the fortieth. `DefEqFVar` is reported separately because
no input can reach it: two free variables with one id are structurally equal, so the syntactic check settles them
before the branch is entered. Lean's `is_def_eq_core` has the same branch, after the same check, and it is
unreachable there too, so keeping it is right and counting it as a coverage gap was not. The same run found
`InferBVar` being counted on a switch arm that a guard four lines earlier makes unreachable; the rule is real, so
it is now counted where the refusal actually happens. The remaining three cold rules each have a test that
reaches them directly, so nothing in the catalog now rests on an argument about why it should be fine.

Two soundness bugs were found in Tenet on 2026-09-17, both by reading what other checkers check rather than by
running anything: a numeric literal was given the type `Nat` without asking the environment what `Nat` is, which
let a file prove `False` with no axioms; and sixteen arithmetic operations were computed from the name alone,
which let a file make `2 + 2 = 4` and `2 + 2 = 2` swap places. Both are fixed, both have regression tests that
reproduce them with the defense off, and the class is now covered systematically.


| Export | Declarations | Result |
| --- | --- | --- |
| `tests/fixtures/Nat.add_succ.ndjson` (format 3.1.0, Lean 4.34.0-rc2) | 7 | checks; recursor for `Nat` derived and equal to Lean's |
| `tests/fixtures/Nat.add_succ.v3.0.ndjson` (format 3.0.0, Lean 4.27.0-rc1) | 20 | checks |
| `Init.Prelude` (Lean 4.34.0-rc2) | 1,824 | 0 failures, 0.2 s |
| `Init.Core` (Lean 4.34.0-rc2) | 3,468 | 0 failures, 0.4 s |
| `Init`, the whole core library (Lean 4.34.0-rc2) | 58,135 (59,591 constants) | 0 failures, 7 s wall clock including parsing (12 jobs); 21 s of checking with 1 job |
| `Mathlib.Data.Real.Basic` and everything it imports (Mathlib master, 2026-09-08) | 179,215 (186,458 constants) | 0 failures, 9.8 s with 12 jobs, 4.2 GB peak |
| all of `Init` from the toolchain's `.olean` files (`tenet check Init.olean --all`) | 64,814 units in 649 modules (includes `partial`/`unsafe` definitions the export omits) | 0 failures, 8 s, 2.5 GB peak |
| **all of Mathlib and its dependencies from `.olean` files** (`tenet check Mathlib.olean --all`, Mathlib master 2026-09-08) | **765,497 units in 10,726 modules** | **0 failures, 6.1 min, 9 GB peak** |
| Mathlib, first 5.9 GB of the export (Mathlib master, 2026-09-08; see note) | 657,351 (673,865 constants) | 0 failures, 16 min with `--low-memory` and 8 jobs, 8.4 GB peak |

Note on the export-based Mathlib row: the exporter, not Tenet, ran out of memory on the
17 GB laptop after writing 5.9 GB; the file ends mid-line. The `.olean` path has no such
limit: modules are memory-mapped and imported constants are decoded on demand, so the whole
library fits. Tenet checked every complete declaration
(reported as INCOMPLETE, exit 3) and rejected none. A complete run needs a machine with
more memory for lean4export.

## Performance

The first Mathlib runs had single declarations taking 30 to 88 seconds. Profiling
`PresheafOfModules.freeObj._proof_2` against Lean's own kernel (`set_option diagnostics
true` and `trace.profiler`) showed Tenet doing 8 million definition unfoldings where
Lean did 30 thousand: the same failing definitional-equality comparison was being repeated
from hundreds of call sites, because the reference caches failures only inside lazy delta
reduction. Tenet now caches them for the whole declaration and re-checks a rejection with
the cache off so verdicts are unchanged (docs/design.md, "The failure cache"). That
declaration went from 9.3 s to 0.5 s (Lean: 0.23 s), and the whole of Mathlib from 6.5 min
to 6.1 min (the slow declarations were a small share of the total); 1,039 of the 765,497 declarations needed the faithful re-check.

The slowest declarations now take 5 to 13 seconds in the parallel Mathlib run, and the
failure cache makes no difference to them. Measured against Lean's own kernel on the same
exports (`LEANCHECK_TIMES=1`, see docs/testing.md), one declaration at a time and one
thread each:

| Declaration | Lean's kernel | Tenet |
| --- | --- | --- |
| `CategoryTheory.instIsIsoIndCoimageImageComparison` | 15.0 s | 11.4 s |
| `CategoryTheory.instAbelianInd` | 1.7 s | 1.1 s |
| `MayerVietorisSquare.biprodAddEquiv_symm_biprodIsoProd_hom_toBiprod_apply` | 7.0 s | 4.4 s |
| `MayerVietorisSquare.sequenceIso._proof_2` | 5.4 s | 3.8 s |
| whole export up to `Mathlib.CategoryTheory.Abelian.Indization`, 220,649 declarations | 116.5 s of kernel time | 88 s wall with 1 job (parse bound), 28 s with 12 |
| whole export up to `...SheafCohomology.MayerVietoris`, 300,181 declarations | 226.0 s of kernel time | 42 s wall with 12 jobs |

So these declarations are inherently expensive and Tenet's kernel is now somewhat faster than
the reference on them single-threaded. In the 12-job runs the same declarations take two to
three times longer than alone (memory bandwidth and the shared garbage collector), which is
where the remaining wall-clock time on Mathlib goes.

Measured on a 12-core Apple M-series laptop with 17 GB, .NET 10, server GC. The reader
parses about 145 MB/s and runs concurrently with checking, so wall time is close to the
larger of the two.

## Re-checking a published formalization

OpenAI's [NavierStokesAndEuler](https://github.com/openai/NavierStokesAndEuler) (commit
`8937a8f`, Lean 4.34.0-rc2, built against Mathlib with `lake build`) formalizes finite-time
blowup for the three-dimensional Navier-Stokes and Euler equations.

| | |
| --- | --- |
| `tenet check <project dir> --all` | **850,211 declarations in 13,068 modules, 0 failures, 680 s** (the whole closure: Lean core, Batteries, Aesop, Qq, the pinned Mathlib, then Euler and Navier-Stokes) |
| `tenet check <project dir>` | 91,178 declarations in 2,486 modules, 0 failures, 212 s (the project's own modules only, imports trusted) |
| `Euler.euler_breakdown_R3` | 89,915 constants, axioms `propext`, `Classical.choice`, `Quot.sound` |
| `Euler.exists_compact_smooth_euler_singularity` | 94,404 constants, same three axioms |
| `NavierStokes.Comparator.navier_stokes_breakdown_R3` | 93,446 constants, same three axioms |
| `NavierStokes.Comparator.navier_stokes_breakdown_periodic` | 89,881 constants, same three axioms |

The axiom lists agree with what Lean itself printed during the build. Mathlib is pinned per
project, and the copy these proofs depend on (`85e3a25e00`) is not the one in the standalone
Mathlib row above (`9b46e33`), so only the `--all` run covers the chain these theorems
actually rest on.

What the run establishes is narrow: a kernel written from the type theory rather than
translated from Lean's code follows every step of those proofs and accepts them, and no
`sorryAx` or extra axiom appears. Whether the formal statements match the informal problem
is a separate question that no kernel can answer.

## The `.olean` reader, checked against Lean's own exporter

Comparing verdicts with Lean's kernel cannot find a bug in the reader. A reader that quietly
drops a hypothesis produces a different, weaker theorem, and both kernels then accept it. That
path is covered by `tenet crosscheck`, which compares every constant Tenet decodes from the
binary format against the same constant as `lean4export` wrote it from Lean's own environment.

Over the whole of `Init` (648 modules) and a Mathlib slice (the closure of
`Mathlib.Data.Real.Basic`, compared across all 8,488 Mathlib modules):

| | `Init` | Mathlib slice | Total |
| --- | --- | --- | --- |
| Constants compared | 59,720 | 38,743 | 98,463 |
| Identical in every field | 59,663 | 38,712 | 98,375 |
| Differing in binder names or implicitness only | 41 | 31 | 72 |
| Same auxiliary declaration realized in a different module | 16 | 0 | 16 |
| **Substantive differences** | **0** | **0** | **0** |

The 41 are elaboration metadata. A binder's name and its implicit or explicit marking are
display and elaboration information that the kernel ignores, so they cannot change a verdict;
most are macro-hygiene names whose hash depends on where elaboration happened. The 16 are
`_private.A.0.Foo` against `_private.B.0.Foo`: one auxiliary declaration, realized in whichever
module first needed it, and the two environments realized it in different places.

Nothing was found that could change what the kernel accepts.

## Lean versions

The tests and the tables above pin Lean 4.34.0-rc2, but the `.olean` reader and the kernel are
checked against several toolchains in CI (the `olean-compat` matrix): each job installs a
toolchain and checks its whole `Init` library in place.

| Toolchain | `.olean` format | Declarations in `Init` | Result |
| --- | --- | --- | --- |
| 4.38.0-rc1 | 5 | 70,315 | 0 failures |
| 4.37.1 | 4 | 68,123 | 0 failures |
| 4.37.0-rc1 | 4 | 68,123 | 0 failures |
| 4.36.0 | 2 | 64,828 | 0 failures |
| 4.35.0 | 2 | 64,658 | 0 failures |
| 4.34.0-rc2 | 2 | 64,814 | 0 failures |
| 4.33.1 | 2 | 64,656 | 0 failures |
| 4.28.0 | 2 | 56,236 | 0 failures |
| 4.24.0 | 2 | 48,588 | 0 failures |
| 4.16.0 | 2, no module system | 21,965 | 0 failures |
| 4.12.0 | **1** | 17,559 | 0 failures |

Reaching back that far took two fixes. Lean before the module system writes a `ModuleData` with
no trailing flag byte, and on a root object at the very end of a file, reading that absent byte
runs past the mapping; absence now means "not a module-system file", which is what it is. And
Lean up to about 4.12 wrote an older header entirely: no flags byte, no version string, the git
hash at offset 6 and the base address at 48. Both were found by pointing the reader at old
toolchains rather than by reasoning about the format.
| 4.20.0 | 38,631 | 5 not checkable, see below |

Reading Lean 4.20.0 found two things worth recording, and one real gap in the kernel.

- **The string literal constant is version dependent.** A string literal reduces to an
  application of one hardcoded constant, and that constant changed with `String`'s
  representation: `String.mk` while `String` was a structure over `List Char`,
  `String.ofList` since the UTF-8 representation. Tenet had 4.34's name hardcoded like the
  reference kernel does, so seven `rfl` proofs about string literals (`String.length_empty`
  and friends) were rejected. It now reads the name from the environment.
- **Old code generator helpers cannot be checked and are skipped.** Up to about 4.20 the old
  code generator wrote `_cstage`, `_spec_` and `_elambda` helpers into the module, and those
  reference constants such as `_neutral` that it added straight to the kernel environment
  without storing them. Lean's own `Environment.replay` never meets them because it skips
  every unsafe constant; Tenet checks unsafe constants, so it recognizes these by name the
  way Lean's `looksLikeOldCodegenName` does and reports how many it skipped (25,485 in `Init`).
- **Five declarations cannot be checked from the files at all.** `Array.eraseIdx.induct` and
  four like it mention names Lean realizes on demand (`.induct`, `.splitter`) and never
  wrote to any `.olean`. Tenet reports them as failures and says no loaded module stores the
  constant. The CI matrix therefore covers 4.28.0 and later.

## Current runs

Everything below was re-run on 2026-09-15, against the versions each project actually pins.

| What | Lean | Result |
| --- | --- | --- |
| Mathlib master and its dependencies | 4.35.0-rc1 | 766,950 declarations in 10,758 modules, 0 failures, 398 s |
| OpenAI's NavierStokesAndEuler, whole closure | 4.34.0-rc2 | 853,307 declarations in 13,241 modules, 0 failures, 637 s |
| The same, on .NET 11 RC1 | 4.34.0-rc2 | identical verdicts, 696 s |
| FLT | 4.34.0-rc2 | 9,821 declarations, 98.1% unconditional, `knownin1980s` 106, `sorryAx` 90 |
| Each toolchain's `Init`, 4.12.0 through 4.35.0-rc1 | seven versions | 0 failures on every one |

The two formalizations pin 4.34.0-rc2 and will move when their authors move them, so checking
them "on the latest Lean" is not something a checker can decide. What is checked is each project
at the version it uses, on both runtimes, with the same answer.

## A runtime default that costs 30%

Reported upstream as [dotnet/runtime#134031](https://github.com/dotnet/runtime/issues/134031).

The garbage collector's adaptive heap sizing, DATAS, is wrong for this workload. Checking
allocates expression nodes continuously and wants a heap that simply stays large; DATAS keeps
shrinking it. .NET 10 left DATAS off for the server collector and .NET 11 turns it on, so a
runtime upgrade alone changes throughput by a third with no code change.

Measured on all of `Init`, twelve jobs, interleaved runs:

| | .NET 10 | .NET 11 RC1 |
| --- | --- | --- |
| Runtime default | 9.8 s | 13.3 s |
| DATAS forced on | 10.1 s | 13.3 s |
| DATAS forced off | 10.3 s | 10.2 s |

The two runtimes are equivalent once the setting is pinned. `System.GC.DynamicAdaptationMode`
is therefore set to 0 in `Tenet.Cli.csproj`, alongside the server collector, so the number does
not move when the host runtime does.

The first reading of this was that .NET 11 was 30% slower. That was wrong: a default changed,
and a default that only matters because this workload is unusual in allocating so steadily.

## Parallel checking

`tenet check` uses all cores by default (`--jobs 1` for the sequential mode). In parallel
mode every constant is first installed unchecked, then each declaration is checked against
that environment on its own thread, with two extra rules that recover exactly the
sequential semantics: a declaration may only refer to constants that precede it in the
export, and duplicate names are reported. Inductive and quotient blocks are re-derived in
a child environment that hides the exporter's versions of their constants, then compared.
The unit tests check that parallel and sequential mode agree and that a forward reference
is rejected in both.

The speedup comes almost entirely from the .NET server garbage collector; with the
workstation collector the checker is allocation-bound and twelve threads gain nothing.

## Evidence the checks are real

A checker that accepts everything would also produce the table above, so:

- `tests/Tenet.Tests/FixtureTests.cs` tampers with a theorem's statement and with a
  recursor's computation rules and requires both to be rejected.
- `LargeExportTests.InitPreludeRejectsSwappedProofs` gives every theorem in the prelude
  the proof of the previous theorem and requires at least 95% of them to be rejected,
  with no collateral failures among untouched declarations. It passes.
- `tenet check --stats` prints kernel work counters. On `Init.Core`: 193,330 type
  inferences, 104,689 definitional-equality checks, 39,952 head reductions, 2,520
  definition unfoldings, 2,149 iota reductions, 337 `Nat` literal evaluations.
- The recursors and constructor metadata Tenet derives from types and constructors alone
  are compared field by field with Lean's for all 615 inductive blocks in `Init`,
  including the nested inductive `Lean.Syntax`.

## Agreement with Lean's kernel

`tools/leancheck` replays an export through Lean's own kernel and `tools/Tenet.DiffTest`
mutates exports and compares the two verdict sets (see `docs/testing.md`). Campaigns so far:

| Export | Variants x mutations | Agreed rejections | Disagreements |
| --- | --- | --- | --- |
| Init.Prelude (seed 1) | 40 x 12 | 8,409 | 0 after the WhnfCore fix (7 STRICT before it) |
| Init.Prelude (seed 2026) | 100 x 10 | 27,048 | 0 |
| Init.Core (seed 7) | 40 x 12 | 30,156 | 0 real; the flagged items were a harness parsing artifact and a recovery-policy difference after a broken quotient block, both fixed in the tools |
| Init.Core (seed 7, rerun with the fixed tools and two more mutation kinds) | 40 x 12 | 17,653 | 0 |
| Init.Core (seed 11) | 100 x 8 | 19,860 | 1 flagged, triaged as Lean's universe-normalization incompleteness after its sharing pass (`PULift.up.inj`; the two universes are equal); see `docs/testing.md` |

Two Lean-side observations from the same runs, reported for completeness: Lean's kernel
segfaults (exit 139) on one mutated Init.Core variant and aborted mid-line on another, both
with ill-formed constants installed unchecked; Tenet reports errors on the same files.

Results for the large exports are kept current by the `check-prelude` CI job, which also
runs a 15-variant differential test on every push.

## Implemented

- Names, levels (normalization, equivalence, `IsGeq`), expressions, substitution.
- Type inference and checking for all expression forms, including projections and literals.
- `whnf` with beta, zeta, delta, iota, projection, quotient, K-like reduction, structure eta
  for major premises, `Nat` literal arithmetic (`add sub mul div mod gcd pow beq ble land lor
  xor shiftLeft shiftRight`), and `String` literal expansion to `String.ofList`.
- Definitional equality with lazy delta reduction, proof irrelevance, eta, structure eta,
  unit-like types, and the reference's caches.
- Axioms, definitions (safe, partial, unsafe), theorems, opaques, mutual unsafe blocks.
- Inductive types: mutual, indexed, reflexive, nested; recursor generation; comparison of
  every derived field with the export.
- Quotients.
- Export reader for format 3.0, 3.1 and 3.2.
- `.olean` reader (format versions 1 to 5, GMP, native and byte array big numbers, the module system's
  `.olean.private` part merged) and in-place checking with lazily decoded imports.

## Limits

- Native reduction (`Lean.reduceBool` / `Lean.reduceNat`) is rejected by design: an
  external checker cannot trust the compiler.
- Definition unfolding per declaration is bounded (`TypeChecker.MaxUnfolds`, default 100
  million) so a non-terminating unsafe definition fails with a deterministic timeout
  instead of hanging; Lean uses a heartbeat limit for the same purpose.
- Memory: the whole export is held in memory. See `docs/testing.md` for the settings that
  trade speed for footprint on very large exports.
