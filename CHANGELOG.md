# Changelog

All notable changes to Tenet. The format follows [Keep a Changelog](https://keepachangelog.com/en/1.1.0/);
versions follow [Semantic Versioning](https://semver.org/).

## [Unreleased]

## [0.13.0] - 2026-12-30

### Added
- **Exports checked on top of a library: `tenet check proof.ndjson --base Init.olean`.** Some tools export only what one
  proof added, such as [Leaner](https://github.com/Uncharted-Intelligence/leaner) with `--export-delta`, and every
  reference to the library then failed. With `--base` they are found in the compiled module and its imports.
  - The base is trusted, not checked; `tenet check Init.olean --all` checks it.
  - The export cannot declare a constant of the base again, and must come from the same Lean version.
  - The axioms the proofs use are printed, since a proof can use a `sorry` that is in the base and still be accepted.

### Fixed
Three files that must be rejected, from the Lean Kernel Arena's bad-prelude tests added on 2026-12-20, were accepted by
0.12.1. Each checks an export from someone you do not trust; none affects a file Lean itself produced.
- **A literal of a `Nat` that is a proposition is refused.** The literal check required `Nat` to have the constructors
  `Nat.zero` and `Nat.succ` at the right types, but not to be a type: in an inductive `Nat : Prop` every literal is
  equal to every other by proof irrelevance, so `0 = 1`. `Nat` must now be `Nat : Type` with no universe parameters
  (arena `bad-prelude/nat-in-prop-lit`).
- **The quotient's constants must all be the quotient's.** The command line checks a `quot` declaration by deriving the
  quotient again with all four of its names hidden, and the file's own constants of those names were hidden too, so a
  `def Quot` or an `axiom Quot.mk` next to genuine quotient constants was never compared (arena
  `bad-prelude/forged-quot-def-prereq`, `bad-prelude/forged-quot-mk-axiom-prereq`). Each of those names the file
  declares must now be the kernel's own quotient constant. Checking `.olean` files was not affected.
- **The quotient's reduction applies only to the quotient's constants.** `Quot.lift f h (Quot.mk r a)` reduced to
  `f a` whatever constants carried those names; it now reduces only when they are the quotient's own.

## [0.12.1] - 2026-12-19

### Fixed
Four things the Lean Kernel Arena's 4.38 suite turned up in 0.12.0.
- **A byte array literal in uppercase hex is refused.** `"byteArrayVal":"AB"` was read; lean4export writes lowercase
  and Lean reads nothing else (arena `renovation/165_byteArrayHexUpper`).
- **Arguments too deep to compare no longer fail a valid proof.** For `f a =?= f b` the arguments are compared before
  `f` is unfolded. When that comparison ran out of stack the declaration was rejected, though unfolding `f` settles it:
  the arena's `perf/discarded-argument-chain` has arguments that differ a million constructors down under a chain of
  definitions that throws them away. The comparison now answers "not known" and the definitions are unfolded.
- **A format 3.2 file is checked by the 4.38 rules whatever Lean it names.** 0.12.0 declined one that named an
  earlier Lean, which is how the arena's hand-written tests are stamped, so 14 files that must be rejected were not
  judged at all. A file that names Lean 4.38 without the features is still declined.

### Changed
- `packaging/arena/tenet.yaml` reports an export that cannot be read (exit 3: invalid UTF-8 in a name or string, a
  malformed byte array) as a rejection, which is what the arena's tests of such files expect. The command line's own
  exit codes are unchanged.

### Fixed
- The Linux download is the native binary again. Since 0.11.6 the trace writer used a JSON call that cannot be compiled
  ahead of time, and the release fell back to a bundle of 32 MB without saying so. An ordinary build now rejects such code,
  CI builds and runs the native binary on every change, and a release without it fails.

## [0.12.0] - 2026-12-18

### Added
- **Lean 4.38.** Its kernel decides differently and it writes both file formats differently, so Tenet has a third set of
  rules, used for files that Lean 4.38 and later wrote; files of earlier versions are checked exactly as before.
  - `.olean` format 5 and export format 3.2. Big numbers are byte arrays instead of GMP integers; one that Lean would
    not write (a partial digit, a leading zero digit, a number small enough for the pointer, a size past the capacity,
    the file or 16 MB) is refused. A file whose format does not go with the Lean version it names is declined.
  - An inductive type declares whether it is impredicative, has rule K, projections, eta and large elimination
    (lean4#16595, #13851). Every claim is checked, the constructors are checked while the types are still opaque, and a
    file that leaves a claim out is malformed.
  - String literals are their UTF-8 bytes and byte arrays have literals (lean4#16917), with `ByteArray.size` and
    `ByteArray.getAsNat!` computed on them.
  - Universe levels are compared completely, for equality and for order. `TENET_COMPLETE_LEVELS` uses the same
    comparison for earlier files, which no longer stops at eight parameters.
  - Eta for partially applied recursors (lean4#15374), unit-like types with fields (lean4#15372), `Quot` in
    `Sort (max 1 u)`, and nested occurrences told apart by binder names (lean4#16524).
- Two files in the negative corpus that Lean 4.38's own kernel accepts. Since a string carries a proof that its bytes are
  valid and the kernel gives every literal one, a file whose `String` asks for something false gets a proof of `False`.
  Tenet takes a literal for what it says only after checking that the file's `String.ofList` builds the same bytes,
  and the byte array operations only where the file's definitions are those functions (docs/divergences.md).
- The differential harness flips the features of inductive types and changes byte array literals.

### Fixed
- Valid proofs from Lean 4.22, 4.24 and 4.26 were rejected, or took so much memory that the check died. Since 0.11.6 the
  `Nat` shortcuts are tested by unfolding the file's definitions, and in those versions `gcd`, `land`, `lor` and `xor`
  recurse on a termination proof that uses `propext`, where unfolding stops. The four were then not computed, and proofs
  that need them failed: 2,323 of them in `Init` from 4.24.0. The test now steps past such a proof by proof irrelevance,
  after checking that the file's `Acc` allows it (docs/divergences.md). A definition that computes something else is still
  refused, as is one that never ends. Lean 4.18, 4.28 and 4.30 and later were not affected.

## [0.11.6] - 2026-12-17

### Fixed
- The check behind the `Nat.div`, `mod`, `gcd`, `land`, `lor`, `xor` and shift shortcuts was circular. Those
  operations are tested at sample values, and while the samples were evaluated the shortcut itself was on, so any body of
  the right type passed and the kernel went on computing as if it were the real operation. A file whose `Nat.div` always
  answers 17 could be told that `Nat.div 17 5` is 3. Every shortcut is now off during the check. Found by
  Mr-Nobody-Anonymous (keithadler/tenet#7, keithadler/tenet-hs#1). It needs a file with its own `Nat.div`; no export of
  Lean's own library is affected, and all of `Init` still passes with no primitive refused. Mathlib master (816,194 declarations in 11,321 modules) was
  rechecked on GitHub's runners with 0 failed.
- A type nested in a container that was itself rejected no longer runs forever. With `mk : Box (Box a) -> Box a`, `Box` is
  refused, and a later type with a field `Box Rose` needed an auxiliary type for `Box Rose`, `Box (Box Rose)` and so on. It
  is now refused too (arena `bugs/nested-in-nonuniform`).

### Added
- **Traces record checking-mode inference as `Check`** and infer-only inference as `Infer`, so a replayer knows whether
  the checks checking mode adds (argument types against domains, domains are types, universe levels) are among a
  step's premises.
- **Traces recall instead of re-deriving.** Tracing used to bypass the kernel's caches, since a cache hit skips the
  steps that justify it; some declarations then redid the same work until the trace ran to many gigabytes. A traced
  result is now remembered by the step that concluded it, and a later request for it records a step that points back
  to that one (`"of"`). Each recall first checks that the step is still in the trace, because a rollback can remove
  it. On a 998-declaration sample of `Init` (Lean 4.36.0, exported by leanout) the trace fell from 13,955,110 steps
  and 826 MB to 1,184,351 steps and 117 MB, and tracing from 17 s to 4.7 s.
- **Derivation traces: `tenet check <file.ndjson> --trace <out.ndjson>`.** Records the steps behind every accepted
  declaration: each rule that fired with the terms it fired on, each inference, normalization and definitional
  equality as a conclusion over its premises, and each local variable as it enters the context. Only the derivation
  that succeeded is kept; a failed attempt (a lazy-delta branch, a fast-mode rejection that is re-checked) is rolled
  back. Terms are hash-consed across the file in lean4export's shapes. This is milestone 1 of a Lean-to-ZFC
  translator ([tenet-zfc](https://github.com/keithadler/tenet-zfc)); the format is in its `docs/trace-format.md`.
  Tracing checks sequentially and bypasses the caches, so it is slow. Without `--trace` nothing changes:
  the new `TraceTests` show the same verdicts with and without tracing on every fixture, and all of `Init` from
  4.35.0 (64,658 declarations) checks with 0 failures in the same time as before. Library API: `KernelTrace`,
  `KernelTrace.Scope`, `TraceWriter`, and `CheckOptions.TraceDecl`.

## [0.11.5] - 2026-11-24

### Fixed
- **A binder annotation is stripped only if it means what its name says.** `optParam`, `autoParam`, `outParam` and
  `semiOutParam` were stripped from binder types by name while an inductive type was checked, as Lean's kernel does. A
  file that declares its own `autoParam` could make a constructor argument look like a proof, give a `Prop` inductive
  large elimination, and prove `False` with no axioms (leanbugs lean-0026, lean4#15704). Tenet 0.11.4 and earlier accept
  such a file. Lean's own kernel accepts it too and the issue was closed upstream as outside its threat model, since that
  kernel assumes the official prelude; Tenet reads files from anywhere, so it does not. The annotation is now stripped
  only when the result is definitionally equal to what was written. The file is in the negative corpus
  (`autoparam-large-elimination.ndjson`), rejected at `Exploit.P`. No verdict on an honest export is meant to change: the
  whole `Lean` library from 4.35.0-rc4 (171,705 constants) still checks with 0 failures. Not rechecked: Mathlib and the
  other large corpora.
- **The matching toolchain is found when elan lives outside `~/.elan`.** `LeanSearchPath.AddToolchainFor` looked
  only in `~/.elan/toolchains`, ignoring `ELAN_HOME`, which elan itself honors. On a machine whose elan is
  elsewhere (a CI container, a shared toolchain directory, a home where `~/.elan` is missing or a dangling link),
  `tenet check` and every tool built on `Tenet.Olean`, such as LeanViz, stopped with `cannot find module 'Init'`
  although the right toolchain was installed. It now looks in `$ELAN_HOME/toolchains` when `ELAN_HOME` is set,
  else `~/.elan/toolchains`; `LeanSearchPath.ElanToolchains()` says which. `ElanHomeTests` builds a fake toolchain
  under a temporary `ELAN_HOME` and fails if the lookup ignores it.

## [0.11.4] - 2026-11-19

### Changed
- **The Lean 4.37 definitional-equality rules, applied to exports from Lean 4.37 and later.** Lean 4.37.0-rc1 is the
  first release whose kernel decides differently since 4.35 (4.36.0 changed nothing in `src/kernel` but dead code).
  Three changes are ported, each read from `type_checker.cpp` and `inductive.h` at `v4.37.0-rc1`:
  proof irrelevance is asked before either side is normalized (lean4#15103); a recursor's major premise is not reduced
  when it is a proof, and is eta-expanded when the recursor eliminates into every sort, which now covers a subsingleton
  structure such as `And` (lean4#15371); and structure eta applies against a partially applied constructor
  (lean4#15373). The fourth change of that series, a wider unit-like rule (lean4#15372), was reverted upstream before
  the release (lean4#16443) and is not ported. The rules are not all in one direction: the eta changes accept more, and
  not reducing a proof accepts less, so a term such as `Acc.rec` on a closed proof that 4.36 unfolded to a constructor
  is stuck in 4.37. Tenet therefore keeps both rule sets and picks by the version in the export or `.olean`
  (`LeanVersion.KernelHasEta437`, `Environment.Eta437`); a missing or unparsable version gets the earlier rules, and a
  4.37 nightly counts from 2026-10-21.
  `tests/fixtures/eta437` holds one export written by each Lean, and `Eta437Tests` checks each under both rule sets:
  the 4.37 file fails at exactly `Eta437.andMajor` and `Eta437.partialCtor` under the earlier rules, and the 4.36 file
  fails at exactly `Acc436.accReduces` under the new ones. The reference kernel of each version gives those same
  verdicts (`tools/leancheck` built on 4.36.0 and on 4.37.0-rc1). Breaking any one of the rules, or the version test,
  fails a test, with one exception: no file was found on which the order of the proof-irrelevance step alone changes a
  verdict under the 4.37 rules, so that step is ported from the source and not pinned by a test.
- **Reads `.olean` format 4.** Lean 4.37 made the layout formerly called 3 the only one and renumbered it, because the
  expression hash stored in the file changed. Tenet computes its own hashes, so the reader change is the version number.
- **An inductive type or constructor type with a loose bound variable is refused up front**, as Lean does from 4.37
  (lean4#16512). Tenet already rejected the reported case later, in the type checker, so no verdict changes.
- **Checked against Lean 4.36.0 and 4.37.0-rc1.** On 2026-11-19, exports written by each
  toolchain's own `leanexport` check with 0 failures: `Init` (58,547 declarations on 4.36.0, 61,002 on 4.37.0-rc1) and
  the whole `Lean` library (167,602 and 175,734). Read from the toolchains' `.olean` files: `Init` 64,828 and 68,123
  declarations, `Lean` 204,139 and 215,726, 0 failures. Differential runs against each version's own kernel, on
  mutated `Init.Prelude` (60 variants) and `Init.Core` (20 variants): 11,565 agreed rejections on 4.36.0 and 11,711 on
  4.37.0-rc1, with no soundness and no strictness disagreement; 3 of the 160 variants were inconclusive.
  The Lean libraries pass with or without the new rules, so they show nothing about the port; the fixtures above do.
  As the negative control, every theorem of `Init` 4.37.0-rc1 that could be given another theorem's proof was
  (44,235 of 44,311): Tenet rejected 43,711 of them (run with `TENET_MAX_UNFOLDS=3000000`, 7,387 s on a loaded machine), the identical set tenet-hs rejected.
  Not rechecked on either version: Mathlib and the other large corpora.
  The Lean Kernel Arena suite as published that day: 90 of 90 must-reject files rejected, 135 of 135 must-accept
  files accepted.
- **`tools/leancheck` uses the exporter Lean ships** (`LeanExport`, bundled since 4.36) and pins Lean 4.36.0; it no
  longer depends on the lean4export repository, whose parser does not build on 4.37 yet. CI exports with the bundled
  `leanexport` from the same toolchain, so the export, the oracle and the `.olean` files it is compared with are one
  Lean. The `olean-compat` matrix adds 4.36.0 and 4.37.0-rc1.
- **Native reduction is declined or rejected according to the Lean that wrote the export.** Lean 4.35 removed in-kernel
  native reduction (`reduce_native` is gone from `type_checker.cpp` from 4.35.0-rc1; `Lean.ofReduceBool` no longer exists, and
  `native_decide` already produced a per-proof axiom on 4.34). For an export from Lean 4.35 or later, `Lean.reduceBool` and
  `Lean.reduceNat` are now ordinary constants, so a file that leans on them fails as a type mismatch (exit 1), as it does in
  Lean. For 4.34 and earlier, and for an export whose Lean version is missing, unparsable or a nightly, Tenet still declines
  (exit 4): those kernels may have accepted it, and Tenet will not vouch for running compiled code. Real 4.35 exports do not
  contain these terms, so no verdict on a real library changes; the difference shows only on hand-written files.
  23 tests pin the version rule and both outcomes, serial and parallel; ignoring the new flag makes 4 of them fail.

### Added
- Two cases in the negative corpus: `partial-constructor-eta.ndjson` (every function into a structure is not its
  constructor; the careless form of the new partial-constructor eta accepts it) and `loose-bvar-inductive.ndjson`.

## [0.11.3] - 2026-10-23

### Changed
- **Checked against Lean 4.35.0.** `Init` exported from 4.35.0 checks with 0 failures in both Tenet (57,919 declarations)
  and the reference kernel, and all of `Init` read from the toolchain's `.olean` files checks with 0 failures
  (64,658 declarations). The CI `olean-compat` matrix now runs 4.35.0 in place of 4.35.0-rc3.
  A differential run of 60 mutated variants of `Init.Prelude` against the 4.35.0 kernel agreed on 14,210 rejections, with
  no soundness and no strictness disagreement. Not rechecked on 4.35.0: Mathlib and the other large corpora.
- **Lean 4.35.0 removed native reduction from its kernel.** `reduce_native` is gone from `type_checker.cpp`, so the
  reference no longer evaluates `Lean.reduceBool` or `Lean.reduceNat`. Tenet still refuses them, which is the
  stricter reading; on a file that uses them Tenet reports a declined declaration where the 4.35.0 kernel reports an
  ordinary type mismatch.

## [0.11.2] - 2026-10-12

### Fixed
- **An export with no metadata record was accepted.** An empty file, or one that is not lean4export output, printed
  `OK: 0 checked` and exited 0, so an exporter that died before writing anything read as a pass. It is now
  `INCOMPLETE` and exits 3, as `tenet-jvm` already did.

### Changed
- **README: "no bug has been found in Lean's kernel" is narrowed to what this project found.** Soundness bugs in
  Lean's kernel were reported and fixed in July and August 2026 (lean4#14576, #14613, #14616, #14806, #14807); Tenet
  did not find them. The README now says so and lists which of those exploits Tenet rejects.

## [0.11.1] - 2026-09-21

### Fixed
- **Checking a project directory could reject sound declarations.** Every module is mapped into one
  environment and each constant was resolved by name alone, first module wins. Two modules may declare the
  same name when neither imports the other, which is ordinary in any project with more than one executable:
  [verso](https://github.com/leanprover/verso) has eight top-level `Config` structures. The second
  declaration was lost, references to it resolved to the first, and the kernel then compared a term against a
  type from an unrelated program and reported a type mismatch that was not there. Verso produced 33 such
  rejections against declarations Lean had just compiled.

  A name now means what the module under check can see: its own declaration first, otherwise whichever
  declaring module is in its import closure, and nothing if the module imports none of them. Only names
  declared by more than one module are tracked, so an unambiguous project is unaffected, measured identical on
  Lean's core library at 64,675 declarations in 654 modules before and after.

  Checking an export is unaffected: an export is one flat environment with no two declarations sharing a name,
  and it goes through a different reader entirely. Arena results do not change.

## [0.11.0] - 2026-09-20

Tenet joined the [Lean Kernel Arena](https://arena.lean-lang.org), which benchmarks proof checkers for Lean.
It scores 70 of 70 on the must-reject corpus and 127 of 127 on the must-accept one, tied with the best there,
and is the only entry on .NET.

### Added
- **The arena submission**, in `packaging/arena/`, kept in this repo so the exit-code mapping gets reviewed
  when the CLI's exit codes change. A CI job downloads the arena's own published test suite on every push,
  runs all 189 files through a self-contained binary with `env -i`, and fails on anything short of a perfect
  score, so a regression goes red here rather than on somebody else's dashboard. `threads: 4` is declared and
  matched with `--jobs 4`: the runner reserves that many CPU slots, and a parallel checker that does not say so
  takes CPU from whatever runs beside it and skews other people's published numbers.
- `tenet check` can **decline** a file instead of rejecting it: exit 4, printing `DECLINED`, when every failure
  is a refusal to vouch rather than a finding that something is wrong. Refusing to believe the output of
  compiled code (`Lean.reduceBool`, `Lean.reduceNat`) is the case that matters, and reporting it as a rejection
  claimed the proof was invalid, which Tenet was never in a position to say. The negative corpus records which
  outcome each case expects and the test fails if either collapses into the other.
- `OleanModule.DeprecationOf` reads `@[deprecated]`: the replacement name, the note and the version, which is
  what a reader needs before acting on a lemma Mathlib has moved on from.
- `OleanModule.KeysInExtension` answers which declarations an environment extension has an entry for, without
  decoding the payload, which is how to ask whether a declaration is protected, noncomputable, a class, or
  carries any other name-keyed attribute. An extension whose entries are not name-keyed reports none rather
  than guessing.

### Fixed
- **The native AOT publish had been failing since it was introduced**, and the release workflow falls back to a
  self-contained build when it does, silently. Two releases shipped 32 MB binaries while the README promised
  4 MB ones. `Trim="true"` on the DATAS runtime option makes it a feature switch, which ILC rejects outright;
  the option is now set without it for AOT builds. Measured after: 4.85 MB and 10 ms to start.
- The substitution memo in `ExprOps.Replace` was a fresh `Dictionary` on each of 21 million calls. It is rented
  from a per-thread pool now: **42% less allocation** on `Init`, 54.6 GB to 31.5 GB, and 37% less collector
  pause. Worth about 1% of wall time, measured on a quiet machine with interleaved pairs, and kept for the
  allocation rather than the speed.
- The GitHub Action and the sample point at the published release. Both have to trail the repo's version until
  a release actually exists, and bumping them inside the release commit made CI download a release that commit
  was about to create.

### Documented
- **Where the time goes**, by counting rather than timing: 252M expression nodes built per `Init` check, 187M of
  them applications, 143M of those from `Replace` rebuilding terms around substituted variables. Not the
  garbage collector, whose allocation and pause are identical at one worker, four and twelve.
- **Why the fast checkers are fast.** `sokonanoda` does Mathlib in a fourteenth of the instructions, and its
  conversion checking uses closures rather than substitution. That is a different evaluator, not a tuned one,
  and adopting it would put at risk the claim this project rests on, since Lean's definitional equality is
  incomplete on purpose and which pairs get decided depends on the reduction strategy. **Speed is deliberately
  not a goal**; the measurements are kept so the question is not reopened from scratch.
- **Why Mathlib costs 1.38x the reference in instructions** where every other corpus is within 8%: 17% of it is
  deriving every recursor and comparing it field by field with what the exporter wrote, which Lean's replay does
  not attempt. It stays.
- **What this says about Lean**: every bug this project has found has been in Tenet, and across all of Mathlib,
  140,000 damaged declarations, 166,048 constants compared against Lean's exporter and six toolchains, no bug
  has been found in Lean's kernel. With its bounds stated, because an independent implementation catches
  defects in the reference's code and not in its design.
- **What kind each divergence is.** Three of six are threat model rather than theory: Lean ships its own prelude
  so it can safely decide things from a name that Tenet cannot, and in each of those Tenet ends up closer to the
  type theory than Lean by doing work Lean can correctly skip.
- An audit of all of Mathlib: 490,619 declarations, 100% resting on nothing beyond `propext`, `Classical.choice`
  and `Quot.sound`, and 39 on `lcProof`, which is the compiler's stub for erasing proofs from `unsafe`
  definitions. Mathlib's CI already guards this with `lean4checker`, so this confirms independently rather than
  discovering.

## [0.10.0] - 2026-09-18

The Lean Kernel Arena found a soundness bug in the first five minutes, and it is in every release
before this one. **If you are running 0.9.0 or earlier, upgrade.**

### Fixed
- **A theorem proved by itself was accepted.** `theorem selfProof : ∀ (p : Prop), p := selfProof`
  instantiated at `False` is a proof of `False`, and Tenet reported it `OK`, one declaration checked,
  no axioms. Both the parallel and the streaming paths add every declaration to the environment up
  front so workers can check in any order, and the ordering guard that makes that safe rejected only
  constants declared *later*, never a declaration naming itself. Self-reference is legitimate for an
  inductive block, a mutual definition block and the quotient block, and is refused everywhere else.
  Found by test `bad/tutorial/014_selfProof` of the [Lean Kernel Arena](https://arena.lean-lang.org).
  Not reachable by mutation, not in the negative corpus, and invisible to agreement with Lean or
  con-leche on Mathlib, because no real export contains a declaration that names itself.
- The reader required index numbers to be dense and in ascending order. The format requires neither;
  every real exporter happens to do both, which is how a reader that insisted on it passed all of
  Mathlib. Gaps are now holes. Referring to a hole is still an error, and so is defining an index
  twice. A test asserting the old behavior described what the reader did rather than what the format
  says, and is replaced by three that assert what is actually required.
- The GitHub Action installed 0.7.0 by default, two releases of soundness fixes behind.
- `check --rules` printed nothing on an export; it was wired only into the `.olean` path.
- `Rule.InferBVar` was counted on a switch arm the loose-bound-variable guard makes unreachable.
- The nightly proved-checker step piped both checkers through `tee`, so neither exit code reached the
  step and a rejection would have reported green.

### Added
- **A negative corpus**, `tests/fixtures/invalid`, of nine well-formed exports that must be rejected:
  `Type : Type`, a non-positive inductive, a `Prop` eliminating into `Sort u`, a swapped proof, a
  squatted `_nested`, a claim laundered through `Lean.reduceBool`, and all three soundness bugs ever
  found in this checker. Checking Mathlib with zero failures is a claim about agreement, not about
  soundness: a kernel whose check returns `true` reports zero failures too, faster. Cases targeting an
  optional defense are also asserted to be **accepted in full when it is switched off**, so the corpus
  cannot drift into files rejected for being malformed.
- **Tenet checks con-leche's own soundness proof.** That checker carries a machine-checked theorem
  that it never accepts a file declaring `False`, and until now the only thing that had checked that
  proof was Lean's kernel, which is what con-leche exists to double-check. 232,881 declarations across
  2,791 modules, 0 failures, and `no_False_declaration` independently reported as resting on
  `propext`, `Classical.choice` and `Quot.sound` alone. It does not remove Lean, since this is a Lean
  proof checked by a kernel calibrated against Lean. It removes the shared implementation.
- `TrustSurfaceTests` reads the names the kernel hardcodes out of its own source and fails unless each
  is accounted for, mapped to the case that attacks it. Writing it found `eagerReduce` unattacked.
- `Trust.Names`, and `tenet audit` reporting which of those names a project defines itself.
- `check EXPORT --names-out FILE`, so coverage across slices can be counted as a union.
- Rule coverage from the nightly Mathlib run: 36 of 39 reachable rules, 1.28 billion firings. All of
  Mathlib reaches no rule that `Init` misses.
- `net8.0` alongside `net10.0`, so a project that has not moved off .NET 8 can use the libraries.
- Badges, and a line saying which one to read.

### Changed
- Coverage is reported as 36 of 39 reachable rules, not 36 of 40. `DefEqFVar` cannot be reached by any
  input, because the syntactic check decides every pair that would satisfy it, exactly as in Lean's
  `is_def_eq_core`. Subsumed rules are listed separately from cold ones.
- The nightly rotates through seven Mathlib slices instead of re-proving one forever.

## [0.9.0] - 2026-09-18

Two ways a file could have talked this kernel into accepting a proof of `False`, both closed.
Neither was reachable by mutation testing; both came from reading what another checker had
already written down about itself.

### Fixed
- A numeric literal was given the type `Nat` by assertion, without checking that the `Nat` in the
  environment was the inductive the literal denotes. An export declaring `def Nat : Prop := False`
  and then `def boom : False := 3` was accepted, with an empty axiom list, and `tenet audit` called
  it unconditional. A literal is now refused unless the environment's `Nat` and `String` are what
  the literal means. This is the most serious thing this project has found in itself.
- An accelerated primitive was trusted from its name alone, which is safe for Lean because Lean
  ships its prelude and is not safe for a checker whose entire job is reading somebody else's file.
  An export declaring `Nat.add := fun a b => a` made Tenet accept `2 + 2 = 4`, false of the
  declaration in front of it, and reject `2 + 2 = 2`, true of it. Each of the sixteen shortcuts is
  now checked before it is taken: eight against their defining equations over free variables, the
  rest at sampled values. A constant that fails is unfolded rather than rejected, so an unusual but
  honest prelude is checked slowly instead of refused.
- The `_nested` namespace, which eliminating a nested inductive derives auxiliary types into, is
  reserved against unrelated declarations rather than only checked on constructor types.
- `Nat.ble`'s equations held only on the newest Lean, because its zero clauses match on both
  arguments. Three toolchain compatibility jobs hung before this was caught.
- The differential harness attributed the primitive divergence in one direction only. Both occur:
  usually Tenet is stricter, but on a damaged `Nat.pow` it is the laxer one, which is the alarming
  direction and the same cause.
- A stack-depth test was asserting against a legal JIT optimization rather than against the guard,
  and failed about one run in thirteen.

### Added
- `net8.0` alongside `net10.0`. The packages carry both, so a project that has not moved off .NET 8
  can reference the libraries. Both builds pass the full suite and check all of `Init` identically.
  .NET 10 is the faster of the two and the one the standalone binaries are built from.
- Agreement with `leanchecker`, which carries a machine-checked consistency proof, over five Mathlib
  slices and 312,904 distinct declarations, both accepting in full with counts matching exactly. A
  nightly job keeps putting a slice to it.
- `docs/specification.md`: the forty rules this kernel implements, each with its typing judgment,
  the method that implements it, and the function in Lean's C++ kernel it corresponds to. A test
  fails if a rule has no row or a row has no rule, so the correspondence can be checked rather than
  believed.
- `docs/divergences.md`: every place Tenet decides something differently from Lean, why, and how to
  switch it off. Anything not listed there is a bug.
- Hostile tests organized by what the checker takes on trust. Each asserts the attack is refused and
  that it succeeds with the defense turned off, so a test cannot pass by testing nothing.
- Complete level equality by case analysis on which parameters can be zero, off by default. It can
  only accept more, never less, and the gap it closes cannot arise on a real export.
- `samples/Tenet.Explorer`: a hundred lines that read Lean from C# with no Lean installed, built
  against the published packages rather than by project reference, so CI checks that what is on
  nuget.org is still usable.

## [0.8.0] - 2026-09-17

Published to nuget.org, and made harder to crash than to answer wrongly.

### Added
- Packages on nuget.org, published by Trusted Publishing: the job asks GitHub for a short-lived
  OIDC token and nuget.org validates it against a policy naming this repository and workflow. There
  is no stored key to leak or rotate.
- `tenet names`: find out what the declarations in a project are called, which every other command
  needs as its input and none of them could answer.
- Declarations resolve by name against a whole project rather than one `.olean` file.
- A catalog of the kernel's forty rules, with a counter at every rule site, so a green run reports
  which rules it exercised instead of only that it passed.
- `difftest --oracle2` asks con-leche who is alone when Tenet and Lean disagree.
- A nightly three-way differential run.
- `readercheck`: damage an export in each of the ways a reader defect would, and assert `crosscheck`
  notices. It previously could not see the defects it exists to catch.

### Fixed
- A term deeper than the stack is rejected instead of aborting the process. A .NET stack overflow
  cannot be caught, so without the guard one pathological declaration takes down every other
  declaration being checked alongside it. The first pass guarded five call sites; an audit found
  eight more.
- The differential harness scored a checker that crashed as a checker that agreed, because a missing
  report read as an empty failure list.
- The rule catalog was missing four rules, so its coverage read as 33 of 36 when it was 36 of 40.
- The edge-case corpus was written against what the checks were meant to do rather than what they
  measurably did.
- `readercheck` in CI ran the oracle's toolchain against the exporter's output, producing 58 spurious
  differences. Its own baseline guard is what caught it.

## [0.7.0] - 2026-09-15

Checked against a checker with a consistency proof, and made to answer to programs as well as
people.

### Fixed
- The GC's adaptive heap sizing (DATAS) is pinned off. It costs this workload about 30% at
  twelve threads, and .NET 11 turns it on by default where .NET 10 left it off, so a runtime
  upgrade alone would have changed throughput by a third. Both runtimes now perform the same.
- `AnalysisLevel` is pinned rather than `latest`: with warnings as errors, a newly released SDK
  could add style rules and break the build with no code change, which the .NET 11 RC did.

### Added
- `tenet check --sarif FILE` writes findings in SARIF, so GitHub code scanning renders a
  rejection on the pull request diff rather than in a log. `--fail-on-axiom` contributes
  findings too, which is the more useful case: a `sorry` that reached the branch shows up
  where someone will see it.
- `tools/bench`, a committed benchmark and a comparison script that exits non-zero on a
  regression. Performance was previously only visible to whoever timed it by hand.
- `tenet check --timing` prints where the time went: mapping, decoding, kernel, and worker
  utilization. On `Init` it shows the same work costing 24.2 s of kernel time on one job and
  56.1 s summed across twelve, which is the parallel contention measured rather than estimated.
- Shell completions for bash and zsh in `completions/`, and a Homebrew formula.
- `tenet <command> --help` answers about that command alone. The full usage block lists nine
  commands and had stopped being something anyone reads to find one flag.
- A determinism test: the same check run sequentially and in parallel, twice, must give the
  same answer. Workers share decode caches, a resolver and an environment, so a race would
  show up as a verdict that depends on thread timing, and nothing else would catch it because
  every large run reports zero failures whichever way a race fell.
- `tenet check --fail-on-axiom NAME` exits non-zero if anything checked rests on that axiom.
  Checking says the proofs are valid; this says they are valid without leaning on something the
  project has decided not to lean on, which is the gate a formalization wants in CI.
- Reports record the SHA-256 of every artifact checked. A verdict is only reproducible if you
  can tell whether the inputs were the same files.
- Standalone native binaries on each release: no .NET installed, 4 MB, and about 7 ms to start
  instead of 27. Reports are now written by a hand-rolled emitter rather than a reflecting
  serializer, which is what made an ahead-of-time build possible and also fixes the field order.
- `.olean` format 1 (Lean up to about 4.12) is read, and the pre-module-system `ModuleData`
  layout no longer overruns the mapping. CI now covers six toolchains from 4.12 to 4.34.
- `--json` on `axioms`, `audit`, `compare`, `crosscheck`, `statement` and `why`. Every command that answers a
  question worth acting on can now answer it to a program; parsing prose was not an interface.
- `--names-out` on `crosscheck`, writing every constant compared, so coverage across several
  export slices can be unioned rather than summed: two Mathlib exports share most of a closure,
  and adding their counts overstates coverage badly.
- A nightly run against Mathlib master, since the `.olean` reader depends on Lean's compiled
  object layout, which is not a stable interface, and per-push CI only checks `Init`.
- A verdict regression test over the edge-case corpus. The large runs all report zero failures
  and would keep reporting it whichever answer were wrong, so nothing previously noticed if a
  refactor quietly changed how structure eta, proof irrelevance, K-like reduction, quotient
  reduction or literal arithmetic were decided.

## [0.6.0] - 2026-09-11

Two questions that a kernel alone cannot answer: is my reader decoding what Lean actually
stored, and are two projects stating the same theorem.

### Added
- `tenet compare A.olean nameA B.olean nameB` asks whether two separately built projects state
  the same theorem, by definitional equality rather than by eye. A kernel never asks whether a
  statement is the intended one; the case a machine can settle is when somebody has written the
  statement independently, and then the question is whether the two agree. Names that carry
  different content in the two projects are reported rather than silently resolved, since a
  shared name meaning two things is how two statements look alike and differ.
- `tenet crosscheck <export.ndjson> <olean|dir>` compares what the `.olean` reader decodes
  against what Lean's own exporter wrote for the same declarations, and classifies each
  difference. Comparing verdicts with Lean's kernel cannot find a reader bug, because a reader
  that drops a hypothesis yields a weaker theorem both kernels accept; this covers that path.
  Over all 648 modules of `Init` and a Mathlib slice: 98,463 constants compared, 0 substantive
  differences.
- The differential harness takes `--kinds` and `--list-kinds`, and carries eleven mutation
  kinds aimed at one kernel feature at a time: universe level normalization, literal
  arithmetic at 0 / 2^31 / 2^63 / 2^64 / 2^128, nested inductive metadata, and recursor and
  constructor arity. Kinds whose result is definitionally equal to the original are marked,
  because those are the ones that find completeness gaps rather than obvious damage.
- `tools/edgecases`, a Lean corpus dense in structure eta, proof irrelevance, K-like reduction,
  quotient reduction, nested and mutual inductives, literal boundaries and universe
  polymorphism, for use as a mutation target. `--tail N` focuses mutation on it.

## [0.5.0] - 2026-09-10

Four questions a kernel can answer about a finished build, beyond "does it check": which
axioms a theorem rests on, which lemma brought each one in, what a statement is built from
and who wrote those definitions, and how much of a whole project stands unconditionally.
Demonstrated on OpenAI's NavierStokesAndEuler and on the FLT project.

### Added
- `tenet why FILE.olean NAME` shows a shortest chain from a declaration to each assumption it
  rests on, naming the module at every step. An axiom list says what a theorem depends on;
  the chain says which lemma brought the dependency in.
  [gonzalgo](https://github.com/vince-gonzalez/gonzalgo) did this first and goes further,
  measuring how far an axiom reaches and flagging theorems that may not need it.
- `tenet statement FILE.olean NAME...` lists the constants a theorem's statement is built
  from, split into those the project under test defines and those coming from established
  libraries. A kernel cannot tell whether a statement means what its prose claims, and the
  usual way that goes wrong is a definition written for the occasion; this says where to
  look. It does not decide whether the statement is right.
- `tenet audit <project dir>` separates the declarations a project has proved outright from
  those resting on an assumption, counts every axiom beyond `propext`, `Classical.choice` and
  `Quot.sound` (not just `sorryAx`, since a named axiom is just as conditional and less
  obvious), and names the declarations that introduce each hole rather than the larger set
  that merely inherits one.

### Fixed
- Four lookups used `Find` where Lean's kernel uses `get`: the structure test behind eta for
  structures and K-like reduction (`is_non_rec_structure`), the first-constructor lookup
  (`get_first_cnstr`), projection reduction (`reduce_proj_core`) and the eta-struct head
  (`try_eta_struct_core`). Lean rejects an unknown name there with "unknown constant"; Tenet
  answered "not a structure" and went on, and could accept a declaration Lean rejects. Only
  reachable when a declaration was installed unchecked, which the differential harness does
  after a failure: seed 59, variant 013 renamed `Eq.refl`'s type to a bare `refl`, and twenty
  `noConfusion` declarations were accepted that Lean rejected.

## [0.4.0] - 2026-09-08

Checked against several Lean toolchains, and used to re-check a published formalization:
OpenAI's NavierStokesAndEuler. The whole import closure re-checked in one pass, 850,211
declarations in 13,068 modules with 0 failures, and its four headline theorems depend on
`propext`, `Classical.choice` and `Quot.sound` only.

### Added
- CI checks the `.olean` reader and the kernel against several Lean toolchains, not only the
  pinned one: each matrix job installs a toolchain and checks its whole `Init` library in place.

### Fixed
- The constant a string literal reduces to is read from the environment (`String.ofList`, or
  `String.mk` for a Lean built before the UTF-8 `String`) instead of being hardcoded, so
  `rfl` proofs about string literals check on older toolchains too. Found by checking Lean 4.20.

### Changed
- Helpers of Lean's old code generator (`_cstage`, `_spec_`, `_elambda`, gone since about Lean
  4.20) are skipped and counted rather than reported as failures: they reference constants the
  generator never stored, so no kernel can check them from module data. Lean's own replay never
  meets them because it skips every unsafe constant.
- An `unknown constant` failure says so when no loaded module stores the constant.
- `tenet show FILE.olean NAME...` prints declarations from a compiled module and its imports.
- `tenet axioms FILE NAME...` prints the axioms a declaration depends on, transitively, the way
  Lean's `#print axioms` does, so a proof can be shown to rest on nothing but `propext`,
  `Classical.choice` and `Quot.sound`, with no `sorryAx`. Works on exports and `.olean` files.

## [0.3.1] - 2026-09-08

Hardening and adoption: a corruption-proof `.olean` reader, the classic attacks as tests, one
command to check a built Lake project, and a GitHub Action.

### Changed
- The `.olean` reader bounds-checks every raw read and requires stored pointers to lead to
  earlier objects, so a corrupted file can only produce an `OleanFormatException`; `tenet check`
  reports it as a file error (exit 2) instead of crashing. A corruption fuzzer (`OleanFuzzTests`,
  on the checked-in `Init.Coe` fixture) exercises this.
- `tenet check FILE.olean --report out.json` writes the outcome as JSON, as the export mode does.
- A GitHub Action (`uses: keithadler/tenet@main`) that installs the released tool and checks a built
  Lake project, with a job summary; CI runs it on `tools/leancheck`.
- `tenet check <project dir>` checks every module a Lake project has built (its `.lake/build/lib/lean`),
  so a project's CI can run one command.
- A declaration that hits the unfolding limit (`DeterministicTimeoutException`) is reported
  once and not re-checked in the faithful mode, which would only repeat the work.
- `AttackTests`: the classic derivations of `False` (non-positive inductives, Girard's
  paradox, large elimination from Prop, and so on) as declarations the kernel must reject.
- `Tenet.DiffTest --timeout SECONDS` (default 1800) kills a checker run that does not finish,
  since Lean's kernel has no unfolding limit and a mutation can send it into a very long reduction.

## [0.3.0] - 2026-09-08

Failed definitional-equality checks are cached, with a faithful re-check on rejection. The
slowest Mathlib declarations are now faster in Tenet than in Lean's own kernel, measured
declaration by declaration on the same exports.

### Changed
- Failed definitional-equality checks are cached for the whole declaration, not only
  inside lazy delta reduction. The slowest Mathlib declarations were repeating the same
  failing comparison hundreds of times; `PresheafOfModules.freeObj._proof_2` went from
  9.3 s to under 0.5 s (Lean's own kernel: 0.23 s), all of Mathlib from 6.5 to 6.1 minutes. A rejected
  declaration is re-checked with the cache off so verdicts stay identical to the
  reference kernel's; `TENET_NO_FAILURE_CACHE=1` turns the cache off. See docs/design.md.
- A rejected declaration no longer leaves partially added constants (a mutual block
  whose second member fails) in the environment.
- `tenet check --stats` also prints the most often unfolded definitions, like Lean's
  `[kernel] unfolded declarations` diagnostics, and how many declarations needed the
  faithful re-check; `--only NAME` works for `.olean` files; `--verbose` names each
  declaration before checking it; `TENET_MAX_UNFOLDS` overrides the unfolding limit.

### Fixed
- `Name.Parse` (and so `--only`) reads all-digit components as numeric, so private names such as
  `_private.Mathlib.Foo.0.bar` round-trip.
- `RecursorInfo.GetMajorInduct` walks lambdas as well as pis, as the reference does; found
  by the CI differential campaign (Tenet rejected `Substring.Raw.noConfusion` on a mutated
  export that Lean accepts).
- Error messages print expressions with a bound (`ExprPrinter.MaxLength`). Terms are shared
  graphs, and printing one as a tree could take memory exponential in its size; a rejection
  in Mathlib's `AlgebraicGeometry.isIso_pushoutSection_of_iSup_eq` ran the process out of
  memory while formatting the message.

## [0.2.0] - 2026-09-08

All of Mathlib and its dependencies (765,497 declarations, 10,726 modules) checked in place
from `.olean` files in 6.5 minutes with zero failures.

### Added
- `Tenet.Olean`: reads Lean's compiled `.olean` files directly (memory-mapped, constants
  decoded on demand, the module system's private part merged). `tenet check Foo.olean`
  checks a module in place; `--all` checks the import closure; `tenet info Foo.olean`.
- `partial` and `unsafe` definitions are checked, as mutual blocks under their own safety.
- `Environment.SetResolver` for constants that live outside the environment.
- `tenet show FILE NAME...` prints declarations from an export.
- `tenet check --low-memory` relaunches with the workstation garbage collector (about a
  third of the memory, 3 to 4 times slower).
- `TypeChecker.MaxUnfolds`: a deterministic timeout on definition unfolding per
  declaration, so a non-terminating unsafe definition fails instead of hanging.
- Tests for K-like reduction, structure eta, proof irrelevance, literal arithmetic,
  unsafe/partial rules, mutual blocks, opaque values, reader robustness, and deep terms.

### Changed
- Checking streams: the export is parsed on one thread while declarations are checked on
  dedicated large-stack worker threads. All of `Init` takes about 7 s wall clock.
- The reader parses table lines with `Utf8JsonReader` (about 145 MB/s).
- Expression metadata is packed into one word; constants' universe arrays are interned.

### Fixed
- `WhnfCore` compared the reduced head of an application by reference instead of
  structurally; with a cache hit this could reject declarations Lean accepts. Found by
  differential testing against Lean's kernel (`tools/leancheck`, `tools/Tenet.DiffTest`).
- Negative `bvar` and `proj` indices are kernel errors rather than crashes.
- A truncated or malformed export is checked up to the problem and reported as INCOMPLETE
  (exit status 3) instead of aborting with a parse error.

## [0.1.0] - 2026-09-08

First release.

- Kernel: names, universe levels with normalization, locally nameless expressions,
  environments, type inference and checking, weak head normalization, definitional
  equality with lazy delta reduction, proof irrelevance, eta for functions and structures,
  K-like reduction, `Nat` and `String` literals, inductive types (mutual, indexed,
  reflexive, nested) with recursor derivation, quotients.
- Export reader for lean4export format 3.0 and 3.1.
- `tenet check` with parallel checking (`--jobs`), `tenet info`.
- Checks all of `Init` (58,135 declarations) and Mathlib up to `Mathlib.Data.Real.Basic`
  (179,215 declarations) with zero failures.

[0.2.0]: https://github.com/keithadler/tenet/compare/v0.1.0...v0.2.0
[0.1.0]: https://github.com/keithadler/tenet/releases/tag/v0.1.0
