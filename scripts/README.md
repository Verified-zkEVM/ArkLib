# ArkLib Scripts 

This directory contains various utility scripts for the ArkLib project.

## Available Scripts

### Build and Validation
- **`validate.sh`** - Recommended convenience wrapper for routine local validation
- **`build-project.sh`** - Compile-only helper (`lake build`)
- **`build_timing_report.sh`** - CI timing/report helper for the library build, the native build, and the validation wrapper
- **`module_times.py`** - Per-module compile-time table that travels with the CI build cache
- **`build_timing_metadata.py`** - Versioned attribution metadata writer/validator for timing artifacts
- **`test-build-timing-report.sh`** - Deterministic report, metadata, and workflow-policy fixtures
- **`update-lib.sh`** - Update ArkLib.lean with all imports from source files, followed by the
  umbrella's long-file exemption `set_option linter.style.longFile 0`
- **`check-imports.sh`** - Check whether `ArkLib.lean` is up to date with all tracked source modules
- **[`check-legacy-imports.py`](#legacy-imports)** - Reject new importers and stale entries
- **`test-legacy-imports.py`** - Test the legacy import checker in temporary Git repositories
- **`check-warning-log.py`** - Fail on scoped warning classes found in a captured build log
- **`AxiomSweep.lean`** (`lake exe axiomsweep`) - Kernel-level axiom/`sorry` accounting and
  the zero-debt gate; see "Axiom Sweep" below
- **`test-axiomsweep.sh`** - Executable fixture matrix certifying the axiomsweep tool itself
  (gate directions, exit-code contract), against the synthetic-taint
  fixtures in `AxiomSweepTestFixtures/`
- **`UniverseRule.lean`** (`lake exe universe-rule`) - The universe rule of record D2 on
  `ArkLib.Interactive` and `ArkLib.Relation`: every universe parameter of a declaration occurs in
  the type of one of its arguments. It checks against the allowlist `universe_rule_allowlist.txt`;
  see "Universe Rule" below
- **`test-universe-rule.sh`** - Fixtures for the universe-rule checker in
  `UniverseRuleTestFixtures/`: a module it must accept, a module it must reject (including
  hand-written declarations named like generated ones), a phantom-universe module it accepts as a
  documented limitation, and the allowlist directions
- **`source-trust-audit.py`** - Deterministic source-token inventory for constructs outside
  the environment sweep's visibility, with optional Git-ref comparison
- **`test-source-trust-audit.py`** - Focused lexer/diff fixtures for the source inventory
- **`check-kernel-bypass.py`** - Fail when a tracked Lean file sets `debug.skipKernelTC` (other
  than to `false`) or calls `addDeclWithoutChecking`, `addDeclCore` or `lean_add_decl`, outside
  comments. A declaration added that way depends on no axiom, so the axiom sweep cannot see it.
  It runs PolyFun's checker, at the PolyFun revision that `lake-manifest.json` pins
- **`ToyProblemRuntime.lean`** (`lake exe toyproblem-runtime`) - Compiled small-parameter checks
  for KoalaBear sextic arithmetic, executable interleaved-RS extraction, and the C6.9 virtual
  output-oracle and exact-extractor paths
- **`FriExtractorRuntime.lean`** (`lake exe fri-extractor-runtime`) - Compiled checks of the
  measured FRI extractor, immutable-input guards, and exact arithmetic and word-read counts.
- **`PlonkRuntime.lean`** (`lake exe plonk-runtime`) - Compiled checks of the PLONK protocol
  block `Plonk.plonk` over `ZMod 17` and `ZMod 13`. The honest prover runs against the oracle
  verifier, and the uniform sampler draws the challenges, from fixed numbers or from `IO.rand`. It
  checks an honest run with its accumulator and quotient, the sign fixture of design record D20
  section 3.5, a rejection under a changed batching challenge, and random honest runs.
- **`Binius64Runtime.lean`** (`lake exe binius64-runtime scripts/binius64/smoke.jsonl`) - Replay
  the synthetic lifted multi-opening smoke test used by validation, as well as JSON/JSONL oracle
  traces for FRI, BaseFold, and SHA-256 openings.
- **`SumcheckRuntime.lean`** (`lake exe sumcheck-runtime`) - Compiled checks of the
  Sumcheck chain (`Sumcheck`) over `ZMod 17`, with CompPoly round messages and inputs. The
  honest provers run against the chain verifier with challenge handlers that answer fixed values
  and log them. It emits nine checks: Horner evaluation, the grid sum and final value of a
  quadratic input, the honest first message, an accepting honest run, a run with the distinct
  challenges 4 and 5 that must end at q(4, 5) = 12,
  the rejection of a false initial claim, the verifier's decision on the honest transcript, and
  the rejection of a cheating first message and of a changed second message.
- **`HachiRuntime.lean`** (`lake exe hachi-runtime`) - Compiled small-parameter checks that the
  nonrecursive Hachi honest-prover path executes: the balanced committer, the computable honest
  lift quotient, the concrete Ajtai lift commitment, and the terminal reveal-and-check. `--full`
  additionally runs the whole composed opening and checks the verifier accepts — it passes, in
  about six minutes, which is why it is not gated: the honest sumcheck prover dominates the cost
  of the entire chain. `--timing` reports per-check costs
- **`check-docs-integrity.py`** - Check the canonical agent guide, local documentation links, and
  that the doc-gen4 tag in `docbuild/lakefile.toml` matches `lean-toolchain`
- **`check-pr-title.py`** - Check a pull request title against the format in `CONTRIBUTING.md`
  and report advice. Use `--strict` to request a failing exit code for an invalid format.
- **`check-writing.py`** - Report editing suggestions for changed prose, files, or a PR body.
  It runs PolyFun's writing checker, at the PolyFun revision that `lake-manifest.json` pins, with
  ArkLib's settings in `check-writing.toml`. Run `lake env true` first if PolyFun is missing from
  `.lake/packages`. It reports listed vocabulary, phrasal verbs, Latin abbreviations, contractions, selected history
  words in reference documents, and approximate sentence lengths. These are optional prompts to
  review wording, not grammar or conformance checks. Leave clear, correct text alone.
  Non-UTF-8 input and symlink sources give advisory input diagnostics; targets are not followed.
  Git and configuration errors fail the command.
- **`check-writing.toml`** - ArkLib's settings for the writing checker: the vocabulary page,
  the paths it skips, where history words count, and which prose is procedural.
- **`test-pr-checks.py`** - Tests for the title check and for ArkLib's writing settings. PolyFun
  tests the checker itself.
- **`pr-scope.py`** - Report what a branch contributes against its pull request base, with
  uncommitted work, merges in progress, generated-file drift, and stale references to deleted
  paths. Its `restore-generated` command restores the generated KB files that CI expects.
  During a merge, that comparison accounts for the selected base and both pending parents.
- **`test-pr-scope.py`** - Tests for `pr-scope.py` on temporary Git repositories
- **`LintStyle.lean`** and **`LintStyle/Checks.lean`** (`lake exe lint-style`) - Lean-native source
  policy with no exception file, including import discipline, whitespace, headers, line/file size,
  hazardous-Unicode checks, and commented-out declarations (`ERR_COMMENT_DECL`). Delete commented
  declaration code or restore it; keyword-led prose, strings, and block comments remain allowed. The
  comment fixtures in `LintStyleFixtures/` run with `lake exe lint-style --self-test` and
  `test-lint-plugin.sh`. The scanner verifies that every tracked Lean file under `ArkLib/` is in the
  `ArkLib.lean` import closure. It also scans every tracked Lean file under `ArkLibTest/`.
  Independently of the plugin, the scanner rejects forbidden option and `nolint`-attribute syntax
  even if module code captures diagnostics or mutates Lean's in-process linter registry. The same
  lexical pass rejects raised elaboration budgets (`set_option maxHeartbeats`, `maxRecDepth`, and
  `synthInstance.*`, code `ERR_BUDGET`): make the proof cheaper instead. This lexical backstop is
  deliberately conservative across literal bodies (and across comments for forbidden options), and
  reserves policy-like quoted identifiers and syntax quotations; suppression examples belong in the
  out-of-scope fixtures. The forbidden-option rules have one exemption: the generated `ArkLib.lean`,
  which imports every module like `Mathlib.lean`, ends with `set_option linter.style.longFile 0`.
  The scanner accepts that command only in the path `ArkLib.lean`, and only as the file's exact last
  line. Every earlier line must belong to the module header: `module`, imports, comments and
  blank lines. The fixtures in
  `LintStyleFixtures/Umbrella/` check the accepted umbrella and each rejected variant
- **`ArkLibLintPlugin.lean`** - end-of-module Lean syntax-tree gate rejecting `set_option` linter,
  pretty-printer, profiler, and trace changes and `@[nolint]` attributes, including suppressions
  nested in tactics, terms, extensible interpolated strings, and diagnostic-capturing commands.
  The plugin supplies precise syntax diagnostics, but it is not a sandbox against arbitrary
  hostile Lean metaprogramming. The independent source pass therefore remains mandatory. The
  plugin accepts `set_option linter.style.longFile 0` only in the main module `ArkLib`, and only
  as the module's last command. The source must end with exactly that line and a newline. The
  plugin checks the module name, not the path: Lake ties the module `ArkLib` to `ArkLib.lean`.
  `test-lint-plugin.sh` elaborates the `LintStyleFixtures/Umbrella/` fixtures as the module
  `ArkLib` and runs an over-limit control with the 1500-line bound

### Dependency Analysis
- **`dependency_analysis/`** - Complete dependency analysis toolkit
  - Generate dependency graphs for all ArkLib modules
  - Interactive exploration of dependencies
  - Visual representations (PNG, SVG)
  - See `dependency_analysis/README.md` for detailed usage

### Knowledge Base
- **`kb/`** - Scripts for syncing and inspecting the repository knowledge base
  - Export bibliography metadata
  - Extract citation usage from `ArkLib/**/*.lean`
  - Regenerate derived KB indexes, scaffold missing cited-paper stubs, and lint KB structure
  - Resolve review context from cited keys or changed Lean files
  - See `kb/README.md` for usage

## Quick Start

### Recommended Routine Validation
```bash
./scripts/validate.sh
```

### Validation With Optional Checks
```bash
# Build API docs too
./scripts/validate.sh --docs

# Build site / blueprint output too
./scripts/validate.sh --site

# Check the axiom/sorry regression baseline too
./scripts/validate.sh --axioms
```

### Generate Dependency Graphs
```bash
cd scripts/dependency_analysis
uv run --no-project --python 3.12 python generate_dependency_graph.py --root ../../ --output-dir ../../dependency_graphs
```

### Compile Only
```bash
./scripts/build-project.sh
```

### Toy-Problem Runtime Gate
```bash
lake exe toyproblem-runtime
```

### Nonrecursive-Hachi Runtime Gate
```bash
lake exe hachi-runtime            # the fast checks; this is what validate.sh gates on
lake exe hachi-runtime --full     # also runs the composed opening (slow)
lake exe hachi-runtime --timing   # per-check timings
```

### Build Timing Helper
```bash
bash scripts/build_timing_report.sh --help
```

### Update Library Imports
```bash
# Update ArkLib.lean with all imports
./scripts/update-lib.sh

# Check if imports are up to date
./scripts/check-imports.sh

# Run only the Lean-native source-policy gate
lake exe lint-style

# Test the build-time suppression plugin against accepted and rejected syntax fixtures
./scripts/test-lint-plugin.sh

```

### Legacy imports

Use `ArkLib/Interactive/` for new code. The
[roadmap](../ROADMAP.md#priority-replace-the-legacy-layer) explains the migration rule.
The Check Imports workflow and `validate.sh` run both commands below.

```bash
uv run --no-project --python 3.12 python ./scripts/test-legacy-imports.py
uv run --no-project --python 3.12 python ./scripts/check-legacy-imports.py
```

The checker scans tracked Lean files for direct imports of `ArkLib.OracleReduction` or its
submodules. It exempts `ArkLib/OracleReduction/` and `ArkLibTest/OracleReduction/`. It reports
each unlisted importer and each missing file or former importer on the
[allowlist](legacy_import_allowlist.txt), then exits with status 1 if it finds any.

After removing the last legacy import from a file or deleting the file, run the following
command and commit the updated allowlist. It removes stale paths and never adds entries.
Keep the paths relative to the repository root, sorted one per line. Use `#` for comments.

```bash
uv run --no-project --python 3.12 python ./scripts/check-legacy-imports.py --prune
```

### Check Docs Integrity
```bash
uv run --no-project --python 3.12 python ./scripts/check-docs-integrity.py
```

### Knowledge Base Indexes
```bash
uv run --no-project --python 3.12 python ./scripts/kb/sync_from_bib.py
uv run --no-project --python 3.12 python ./scripts/kb/extract_lean_citations.py
uv run --no-project --python 3.12 python ./scripts/kb/regenerate.py
uv run --no-project --python 3.12 python ./scripts/kb/check_generated.py
uv run --no-project --python 3.12 python ./scripts/kb/lint.py
uv run --no-project --python 3.12 python ./scripts/kb/review_context.py --files ArkLib/ProofSystem/Fri/Spec/SingleRound.lean
```

### Axiom Sweep

Kernel-level accounting of what every `ArkLib.*` declaration ultimately depends on — the
same information as `#print axioms`, computed for the whole library at once from the built
`.olean` data (so private and macro-generated declarations are included and no source
heuristics are involved). Requires a completed `lake build`.

Building the executable links VCVio's FFI static libraries, whose C sources live in git
submodules that Lake does not fetch; `./scripts/validate.sh --axioms` and CI initialize
them automatically, but on a direct first `lake exe axiomsweep` you may need:

```bash
git -C .lake/packages/VCVio submodule update --init --recursive
```

```bash
# Summary: total declarations, sorryAx-tainted, non-standard-axiom-tainted
lake exe axiomsweep

# Full per-declaration report (name, module, kind, line, axioms)
lake exe axiomsweep --out /tmp/axiom-report.json

# Zero-debt gate
lake exe axiomsweep --check
```

`--check` fails if any swept declaration depends on `sorryAx` or on an axiom beyond `propext`,
`Classical.choice` and `Quot.sound`. That includes native-compiler trust (`Lean.ofReduceBool`,
`Lean.trustCompiler`, and the per-declaration `…._native.<tactic>.ax_<n>_<n>` axioms minted by
`native_decide`-style tactics). There is no baseline or allowlist. A PR may be opened with
unfinished proofs, but it must be `sorry`-free before it merges into `main`. A result whose
proof is still open is tracked as an issue and merges once it is proved. CI and
`./scripts/validate.sh --axioms` both run the check enforcing.

The tool itself is certified by `./scripts/test-axiomsweep.sh`, which builds the isolated
`AxiomSweepTestFixtures` library (deliberate synthetic taint of every shape the sweep
reasons about: direct and transitive `sorry`, axiom-in-type, mutual-inductive inheritance,
generated native-trust names and near-miss collisions, and an unimported file) and checks
report determinism, every gate direction, and the exit-code contract (`1` = taint verdict,
`2` = infrastructure failure). CI runs it as an enforcing step:

```bash
lake build AxiomSweepTestFixtures
./scripts/test-axiomsweep.sh
```

### Universe Rule

Record D2 (`docs/design/interaction-rebuild/D2-ownership-and-universes.md`, "Universe policy")
requires every universe parameter of an ArkLib declaration to occur in the type of one of its
arguments. A universe that only the result type, a structure field or a `Prop` body mentions gets
a fresh value at each use. `lake exe universe-rule` checks the rule on every constant in a module
under `ArkLib.Interactive` or `ArkLib.Relation`. It opens the constant's type with
`forallTelescopeReducing`, collects the level parameters of the binder types, and reports each
level parameter it did not collect as one line `module declaration universe`. It skips constants
that Lean generates from a user declaration (recursors, matchers, equation lemmas, compiler
auxiliaries, constructors, projections and derived instances) and checks their source
declaration instead. It recognizes a generated constant from Lean's data, not from its name
alone. Recursors, auxiliary recursors, `noConfusion`, matchers, constructors and projections are
marked by Lean itself. A constant recognized only by its name is skipped under three more
conditions. It has no declaration range of its own. Its parent name is a constant with exactly the
same level parameters. Lean's predicate for the kind holds where one exists: a reserved
equation-lemma name, or a theorem for an auxiliary lemma. `skipReason?` in `UniverseRule.lean`
lists the rules. Requires a completed `lake build`.

The rule is a syntactic condition, and the checker is a regression gate for it. It catches
constants without arguments and universes that only a structure field, the result type or a
`Prop` body mentions, and the allowlist keeps each exception explicit. It does not guarantee that
unification determines each universe at a use. An occurrence can vanish under reduction, as in
`UniverseRuleTestFixtures/Phantom.lean`, which the checker accepts, and an argument of type
`Type (max u v)` determines neither universe. The evidence that clients need no universe
annotations is `ArkLibTest/Interactive/UniversePolicy.lean`. The design note
`docs/design/interaction-layer/universe-policy.md` ("What the rule and the checker guarantee")
gives the details.

```bash
# Check against scripts/universe_rule_allowlist.txt
lake exe universe-rule

# List every violation and exit 0
lake exe universe-rule --report

# Also list the skipped generated constants that would break the rule, with the skip reason
lake exe universe-rule --report --explain-skips
```

Each line of `universe_rule_allowlist.txt` is a violation line, then ` # `, then a reason:
`adversary` for the policy exception (`AdversaryModel`, `ExtractionInterface` and the
declarations that take them), or `pending: ...` for a violation that a planned change removes.
The allowlist holds only the policy exception. The check fails when a violation is not on the
allowlist, and also when an entry matches no violation. A change that fixes a violation
therefore deletes its entry in the same PR. Exit status `1` is a rule verdict and `2` an
infrastructure failure. `./scripts/validate.sh`, and therefore CI, runs
`./scripts/test-universe-rule.sh` and then the check.

### Source Trust Inventory

`source-trust-audit.py` complements axiomsweep by lexically scanning every tracked
Lean file under `ArkLib/` and `ArkLibTest/`, whether imported or not. It masks nested comments, strings,
and quoted identifiers, then inventories exact admission, `example`, explicit-`axiom`, and
native/compiler-trust reference tokens. This sees admissions in examples and
defaults/autoparams that attach to no environment declaration. It deliberately reports rather
than bans `sorry` debt, and native references are conservative visibility because metaprogram
syntax quotations can mention a tactic without executing it. The kernel-level sweep owns the
enforcing taint verdict and zero-native-trust floor.

```bash
uv run --no-project --python 3.12 python scripts/test-source-trust-audit.py
uv run --no-project --python 3.12 python scripts/source-trust-audit.py --base-ref origin/main --json /tmp/source-trust.json
```

### `build_timing_report.sh`

Helper used by CI to measure and render build timings for the library build, the native build,
and the `./scripts/validate.sh` path. The library build starts from the cached `main` build, so
its wall time covers only what the change invalidated. The report therefore also lists the
modules Lake rebuilt against their times in the module table restored with the cache (see
`module_times.py` below). Each timing artifact records the measured checkout, PR head/base,
dependency-manifest hash, cache provenance, and runner image, and carries the module tables
before and after the run; the report shows wall time beside `user + sys` CPU work. This supports
[`../.github/workflows/ci.yml`](../.github/workflows/ci.yml).

The three measurements share one tree and run in order, so each leaves it warmer than the last.
`native_build` exists to hold the `.c.o` chain that the compiled executables link
(`toyproblem-runtime`, `hachi-runtime`, `sumcheck-runtime`, `fri-extractor-runtime`,
`plonk-runtime`, and `binius64-runtime`): that is the
cost which swings on `.lake` cache state,
and billing it separately keeps the validation wrapper's row comparable across dependency bumps.
Any new compiled executable run by `validate.sh` has to be added to that command as well. See
[`../docs/wiki/quickstart.md`](../docs/wiki/quickstart.md) for how to read the rows.

`./scripts/test-build-timing-report.sh` exercises metadata validation, module-table updates,
rendering with and without a restored build, native-command ownership, and the stale-run guard in
the trusted reporter.

### `module_times.py`

Keeps `.lake/build/arklib-module-times.json`, the latest compile time of every ArkLib module.
After each CI build, `update` overlays the `Built <module> (<time>)` lines from the build logs
and drops modules whose source file is gone. Lake rebuilds a module whenever its source or an
import changes, so each entry was measured against the inputs the module still has, and the
table's sum estimates clean-build compile time. The table is saved with the build cache on
`main`.

```bash
uv run --no-project --python 3.12 python scripts/module_times.py update .lake/build/arklib-module-times.json \
  --commit "$(git rev-parse HEAD)" /tmp/build-timing/library_build.log
```

## Requirements

- uv (selects Python 3.12 for Python scripts)
- Lean 4 (for Lean scripts)
- Graphviz (for dependency visualization)

## Notes

- Most scripts should be run from the ArkLib root directory
- Python scripts require the virtual environment to be activated
- Some scripts may require specific Lean toolchain versions
- `validate.sh` is the recommended local wrapper; use the lower-level scripts directly when you
  want to run or debug one piece in isolation
- `validate.sh` enforces a zero non-`sorry` warning budget across `ArkLib/**`
- New `ArkLib/**/*.lean` files must be staged before `update-lib.sh` or `check-imports.sh`
