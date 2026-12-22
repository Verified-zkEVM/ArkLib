# Quickstart

This page is the recommended agent playbook for commands and validation.
Use it as the main guide for routine local checks.

## Python tooling

Install [uv](https://docs.astral.sh/uv/getting-started/installation/) for
all repository Python entry points, including validation scripts and CI.
CI uses uv 0.13.6. The uv commands below select Python
3.12; uv downloads it if needed. Run them from the repository root.
These checks use only the standard library. `--no-project` runs them without
installing a Python package or creating a project environment.

## Dependency versions

Before a large contribution or a forward-port, fetch the intended upstream remote and
compare your branch with its merge target (`git log HEAD..origin/main --oneline`,
`git diff HEAD origin/main -- lean-toolchain lakefile.toml lake-manifest.json`).
Review intervening API additions before writing replacement infrastructure. If the
checkout contains unrelated work, use a separate worktree for the forward-port and
leave that work intact.

`lean-toolchain` names the Lean release. `lakefile.toml` declares the direct dependency
revisions; Mathlib and PolyFun arrive through those packages. `lake-manifest.json` records the
exact resolved revision of every package, so read it, not this page, for the current versions.
Dependency updates normally use CompPoly and doc-gen4 release/patch tags matching ArkLib's Lean
toolchain, and an exact VCVio commit reachable from upstream `main`. doc-gen4 is pinned in
`docbuild/lakefile.toml`; bump it with `lean-toolchain` (`check-docs-integrity.py` checks that the
two match), and check the CI docs cache paths noted beside that pin. `docbuild/` commits no
toolchain file of its own: `lake update Arklib` writes a git-ignored copy. An
unreleased CompPoly fix may use a documented exception in the dependency PR body: state why the
matching release is insufficient, link the upstream change, and identify the actual merged commit
used. Preserve this rationale when rebasing or rewriting that PR; the manifest alone does not
explain it. Do not invent a release tag or assume a PR head will be its eventual merge revision.

A side-branch dependency pin is for a **draft integration PR only**, with the upstream PR and a
repin-before-merge obligation recorded. After upstream merge, use the actual post-squash/rebase
commit or published tag, update the manifest normally, rebuild and run full validation, and rebase
and revalidate dependent PRs. A draft's successful check against a side-branch SHA does not waive
this merge condition.

## Dependency validation

The dependency-upgrade PR author records the upstream change, resolved revision and any release
exception in the PR body. A maintainer verifies the actual pins, rebased dependents and fresh
validation before merging. After upstream merge, edit `lakefile.toml` to the verified merged
revisions or matching tags, then resolve and validate normally:

```bash
lake update VCVio CompPoly
lake exe cache get
./scripts/validate.sh --axioms
```

`lake update` intentionally resolves dependency refs again. To reproduce an existing lock, run
`lake build` to materialize its recorded commits; do not update just to load that graph.
Review current-API references when changing dependencies. Prefer owning module names for library
routing; preserve immutable paper/source snapshots only as explicitly labelled provenance.

A newer PolyFun revision must be validated against VCVio
before ArkLib can adopt it, so a VCVio bump and its PolyFun revision move together.
ArkLib uses native measures throughout its probability statements; the
[migration ledger](../design/native-measure-ledger.md) records the conversion and upstream API map.
Validate a changed dependency set with `./scripts/validate.sh --axioms` before merging.

## Build artifacts and focused checks

Run each check on a coherent source and dependency graph with the intended toolchain and
`lake-manifest.json`. Verify that every imported module, including transitive dependencies,
resolves to its intended source revision. Let Lake rebuild dependencies in order for that graph;
do not switch revisions or replace imported outputs through unrelated concurrent work while checks
run. After changing source or dependency revisions, run `lake build` and the required validation
on that graph; cached artifacts from another revision do not validate it.

For focused checks, prefer `lake build ArkLib.Path.To.Module`. A direct `lake env lean` invocation
does not inherit the package's Lean options or build-time source-policy plugin. In particular,
a probe using default `autoImplicit` can accept an undeclared parameter that the project rejects.
Treat such a probe as provisional until the source passes the project build.

## Recommended Validation

Install uv first, as [Python tooling](#python-tooling) describes. The validation stops before
the Lean build if uv is absent.

For a convenient routine check, run:

```bash
./scripts/validate.sh
```

On a cold clone, fetch precompiled dependencies first:

```bash
lake exe cache get
./scripts/validate.sh
```

Validation also runs the native-probability retirement fixtures and
`lake exe retiredsweep --require-empty`. This gate rejects direct retired API references in
ArkLib declaration types and bodies, without a baseline exception. See
[probability conventions](probability-conventions.md) when porting an older branch.

## Validation By Change Type

### Existing Lean files only

```bash
./scripts/validate.sh
```

### Added, renamed, or deleted files under `ArkLib/`

```bash
git add path/to/newfile.lean
./scripts/validate.sh
```

`./scripts/update-lib.sh` only considers tracked files, and fails fast if untracked
`ArkLib/**/*.lean` files are present.

### Compile-time acceptance tests

Place examples and regression tests under `ArkLibTest/`, mirroring the production module path.
Run `lake test` to build them; `./scripts/validate.sh` runs this target by default and rejects all
test warnings, including admissions. Stage new tests so source linting and the trust inventory
include them. Production modules must not import tests.

Typed Interaction PRs also have a focused hosted check, including when stacked on a feature
branch. It compiles all tracked modules under `ArkLib/Interactive/`, `ArkLibTest/Interactive/`,
`ArkLib/ProofSystem/Sumcheck/` and `ArkLibTest/ProofSystem/Sumcheck/` with
the existing build-time source-policy plugin and rejects every warning in those modules,
including admissions. This is early feedback, not a replacement for `lake test` or the full
validation/axiom gate before merging to `main`. The semantic acceptance requirements live in
[`../design/01c-access-execution-contract.md`](../design/01c-access-execution-contract.md).

### Lean source-policy checks

```bash
lake exe lint-style
```

`./scripts/validate.sh` runs this gate by default. The Lean executable scans every module imported
by `ArkLib.lean` and every tracked `ArkLibTest` module, parses import headers with Lean itself, and has no exception file. It allows
project-specific mathematical Unicode notation, while rejecting invisible controls, bidirectional
controls, and nonstandard space characters that can conceal source changes. It also rejects
blanket package-root imports. The normal `lake build` loads ArkLib's Lean syntax-tree plugin, which
rejects source-level linter suppressions in their actual parsed context.

The text gate is a separate check that fails closed. It rejects `set_option` for `linter`,
`pp`, `profiler`, `trace`, `maxHeartbeats`, `maxRecDepth`, and `synthInstance.*` in `ArkLib/`,
`ArkLibTest/`, and the generated root `ArkLib.lean`, including comments and literal bodies.
It also rejects `nolint` attribute heads in active code and in literal bodies. A quoted identifier
or a syntax quotation that looks like a forbidden spelling also fails the gate. Put policy examples in `scripts/LintStyleFixtures`,
which is outside those source trees.

The forbidden-option rules have one exemption, in the umbrella only. `./scripts/update-lib.sh`
ends `ArkLib.lean` with `set_option linter.style.longFile 0`. The umbrella imports every module
and outgrows the 1500-line limit. Mathlib's `longFile` linter skips `Mathlib.lean` by module name
for the same reason.

The text gate accepts the command only when all of these hold:

- the path is exactly `ArkLib.lean`;
- the command is the file's last line, spelled exactly as above;
- every earlier line belongs to the module header: `module`, imports, comments and blank lines.

The build plugin accepts the command only when all of these hold:

- the main module is `ArkLib`;
- the command is the module's last command;
- the source ends with exactly this line, followed by a newline.

Both gates still reject every other forbidden option in the umbrella. The text gate rejects this
command under every other path, and the plugin rejects it in every other module. The plugin does
not check the path: Lake ties the module `ArkLib` to `ArkLib.lean` at the package root.
`./scripts/check-imports.sh` compares the whole umbrella with the generator's output.

The header policy understands the Lean module system, so `module`, `public import`, `meta import`
and `import all` all parse, and it pins the canonical header order every file under `ArkLib/`
follows. See [`module-system.md`](module-system.md).

If the task is specifically Lean warning cleanup, follow
[`../skills/fix-lean-warnings.md`](../skills/fix-lean-warnings.md).

### Filling a `sorry`, or work that must stay axiom-clean

```bash
./scripts/validate.sh --axioms
```

This first runs `./scripts/test-axiomsweep.sh`, the executable fixture matrix under
`scripts/AxiomSweepTestFixtures/` that certifies the sweep tool itself (gate directions and the
exit-code contract). Then it runs `lake exe axiomsweep --check`, a kernel-level sweep of every
`ArkLib.*` declaration's axiom dependencies (the `#print axioms` information, library-wide). The
check fails if any declaration depends on `sorryAx` or on an axiom beyond `propext`,
`Classical.choice` and `Quot.sound`. That includes native-compiler trust (`Lean.ofReduceBool`,
`Lean.trustCompiler`, and the per-declaration `…._native.<tactic>.ax_<n>_<n>` axioms that
`native_decide`-style tactics mint). There is no baseline or allowlist.

The sweep cannot see a declaration added with `debug.skipKernelTC` set, or through the kernel's
unchecked entry points: the kernel never checked it, and it depends on no axiom.
`scripts/check-kernel-bypass.py`, which `validate.sh` runs, rejects those routes in every tracked
Lean file. It reads source text, so it cannot see code that builds the option name at run time.

A PR may be opened with unfinished proofs, but it must be `sorry`-free before it merges into
`main`. A result whose proof is still open is tracked as an issue and merges once it is proved.

CI enforces both the fixture matrix and the library regression check (see `ci.yml`).
It also runs `scripts/source-trust-audit.py` over every tracked Lean file under `ArkLib/` and `ArkLibTest/`.
That deterministic, comment/string-aware inventory reports source-only constructs that an
environment sweep cannot see reliably: admissions in examples or defaults/autoparams and
constructs in files outside the imported roots. Compare this inventory with the PR base when
checking for new admissions, for example with
`uv run --no-project --python 3.12 python scripts/source-trust-audit.py --base-ref origin/main` after fetching the canonical base.
The inventory complements the kernel sweep; neither a net count nor a refreshed baseline
substitutes for reviewing new source admissions. Working branches may still contain unfinished
proofs while their PR is under review.

### Docstrings, blueprint, or website changes

For prose-only docstring corrections or citation relocation, run the normal validation gate,
compile the changed Lean modules directly, and verify citation keys and links. Full API
documentation generation is optional for these edits; it also processes imported dependencies
and can be substantially slower than a warm Lean build.

When changing documentation rendering, build configuration, or generated API-page behavior, or
when a complete API preview is requested, run:

```bash
./scripts/validate.sh --docs
```

For website or blueprint output, run:

```bash
./scripts/validate.sh --site
```

`./scripts/build-web.sh` assembles the site, and skips blueprint generation if `leanblueprint`
is not installed. If blueprint output matters, install it first:

```bash
uv tool install --python 3.12 leanblueprint
```

### Pull request scope and generated files

The scope tool compares the tracked work tree, including committed and uncommitted changes, with
the merge base for the selected review base. Use the PR's actual target branch in a stack.
For a PR targeting `main`:

```bash
uv run --no-project --python 3.12 python scripts/pr-scope.py summary --base origin/main
```

During a pending merge, the comparison accounts for both parents and the selected review base.
Every command prints the merge warning. If generated KB files drift, the summary gives a
`restore-generated` command that restores from CI's comparison source, rather than the latest
version of `main`. The [PR preparation workflow](../skills/make-pr-ready.md) explains the audit.

### Prose, titles, and pull request descriptions

Use the [writing workflow](../skills/write-technical-prose.md) for documentation, comments,
docstrings, commit messages, and PR or issue text. It applies outside PR preparation too.
The [writing guide](writing.md) gives the rules and their STE adaptations. Its rules are advice.

For a PR targeting `main`, check changed prose with:

```bash
uv run --no-project --python 3.12 python ./scripts/check-writing.py --base origin/main
```

The command runs PolyFun's writing checker from `.lake/packages/PolyFun`, at the revision that
`lake-manifest.json` pins. In a fresh clone, run `lake env true` first to fetch it.

For a stacked PR, use its actual base instead. The checker reads affected paragraphs, list items,
and table cells. It suggests a review of listed vocabulary, phrasal verbs, Latin abbreviations,
contractions, history words in reference documents, and approximate sentence lengths. Read each
suggestion before you edit. Leave clear, correct text alone. A successful check does not establish
clarity, STE dictionary compliance, or preservation of the source's meaning.

To review a draft before you publish it, provide the text on standard input:

```bash
uv run --no-project --python 3.12 python ./scripts/check-writing.py --stdin description < /tmp/pr-description.md
uv run --no-project --python 3.12 python ./scripts/check-pr-title.py "feat(fri): prove query soundness"
```

The writing checker exits successfully when it reports suggestions. CI's prose check is advisory.

The title format comes from [CONTRIBUTING.md](../../CONTRIBUTING.md#title-format).
The title check is also advisory. Pass `--strict` to request a failing exit code for an invalid format.

When you evaluate the standard or its workflows, check the complete guidance too:

```bash
uv run --no-project --python 3.12 python scripts/check-writing.py \
  AGENTS.md CONTRIBUTING.md docs/wiki/writing.md docs/wiki/writing-vocabulary.md \
  docs/skills/write-technical-prose.md docs/skills/make-pr-ready.md .github/pull_request_template.md
```

Read the findings and review the rules that need judgment. This self-check remains advisory.
CI tests the checker's behavior. It does not require zero findings from the guide text.

## Important Notes

- `./scripts/validate.sh` is the recommended convenience wrapper for routine local validation.
  `./scripts/validate.sh --help` lists its default and optional checks.
- By default it runs `lake build` and `lake test`, rejects non-`sorry` warnings under `ArkLib/` and
  every warning under `ArkLibTest/`, runs the Lean-native source-policy gate and its plugin tests,
  runs the retired-API sweep, runs the compiled `toyproblem-runtime`, `hachi-runtime`,
  `sumcheck-runtime`, `fri-extractor-runtime`, and `plonk-runtime` checks, runs the `main` of
  every `ArkLibTest`
  file that defines one, checks generated imports, tests the build-timing report, checks
  documentation integrity, and lints knowledge-base inputs.
- The lower-level scripts remain valid when you only want one specific check.
- `docs/kb/_generated/**` freshness is handled by the KB workflow's rolling generated-files PR,
  not by ordinary PR validation (see [generated files](generated-files.md)).
- `scripts/build-project.sh` is a compile-only helper, not the convenience wrapper.
- `scripts/README.md` is the inventory of helper scripts.
- Only run docs and site builds when those surfaces are relevant; they are slower and more
  tool-dependent than normal Lean builds.
- `--lint` remains a deprecated compatibility flag; style linting is always enforced.

## Checking axiom hygiene correctly

New declarations may depend only on a subset of `{propext, Classical.choice, Quot.sound}`.
Custom axioms, new admissions, and native-compiler trust dependencies must not merge (see
[Review and Merge Readiness](../../CONTRIBUTING.md#review-and-merge-readiness)). Two traps make a
naive check report success on something that should fail:

- **`#print axioms` is only meaningful for declarations that elaborated cleanly.**
  (`Lean.collectAxioms` does traverse both the type and the value, so a `sorry`-patched
  statement *does* report `sorryAx` — but a declaration that failed to elaborate outright may
  not exist to probe at all, and probing a *different*, successfully-elaborated declaration
  proves nothing about the broken one.) Check the file compiles with zero errors first; a
  belt-and-braces `(← getConstInfo n).type.hasSorry = false` assertion is cheap in sweep
  metaprograms. A silent `#print axioms` result on its own is not evidence the intended
  statement was proved.
- **A metaprogram sweep over the environment silently skips private declarations**, whose internal
  names are mangled. De-mangle with `Lean.privateToUserName?` before filtering by module, or the
  sweep will quietly under-report.

When reporting results, prefer "axiom-clean against the baseline" over "axiom-free", and state the
counting basis (public / source-level / all-non-internal) — declaration totals are not comparable
across differently-written probes, whereas the set of `sorryAx` carriers is.

## Compiled execution checks

Review [algorithmic implementation](../../CONTRIBUTING.md#algorithmic-implementations)
separately from code generation. A `noncomputable` definition can still describe concrete
computational steps. A keyword search or axiom report cannot determine whether classical choice
replaces those steps. The [PR review workflow](../skills/make-pr-ready.md) covers this distinction.

Some things a theorem cannot state — that a definition compiles to code at all, and that running
it gives the expected answer — are checked by compiled executables under `scripts/`, declared as
`lean_exe` targets in `lakefile.toml` and run by `validate.sh`:

| target | file | what it certifies |
| --- | --- | --- |
| `toyproblem-runtime` | `scripts/ToyProblemRuntime.lean` | the toy-problem launch cone |
| `hachi-runtime` | `scripts/HachiRuntime.lean` | the nonrecursive Hachi honest-prover path |
| `sumcheck-runtime` | `scripts/SumcheckRuntime.lean` | Nine checks of the Sumcheck chain over `ZMod 17` with CompPoly messages and inputs: Horner evaluation, the grid sum and final value of a quadratic input, the honest first message, an accepting honest run and its final claim, a run with the distinct challenges 4 and 5 that must end at q(4, 5) = 12, the rejection of a false initial claim, the verifier's decision on the honest transcript, and the rejection of a cheating first message and of a changed second message. |
| `fri-extractor-runtime` | `scripts/FriExtractorRuntime.lean` | measured FRI extraction, input guards, raw interpolation corner cases, and exact small instruction counts |
| `plonk-runtime` | `scripts/PlonkRuntime.lean` | Five checks of the PLONK protocol block: an honest run over `ZMod 17` with its accumulator and quotient, the sign fixture of design record D20 (quotient `2X² + 7X - 1`, batch `11` at `2`, legacy sign `9`), a rejection under a changed batching challenge, and random honest runs drawn by the uniform sampler. |

**Put them here, not under `ArkLib/`.** A file under `ArkLib/` is picked up by the generated
library root, so a `#eval` in one is paid on every build by everyone; and `#eval` runs in the
interpreter, which is far slower than compiled code. The pattern each file follows is a
`check : String → Bool → IO Unit` that throws on failure, a `run : IO Unit` listing the checks,
and `def main := run`.

Two things to get right when adding one:

- **Make each check lazy** — `def myCheck : Unit → Bool := fun _ => …`, not `def myCheck : Bool`.
  Top-level values of non-function type are evaluated at *module initialization*, so an eager
  check runs before `main` does. A slow one then hangs the executable before it can print
  anything, and per-check timings all read zero because the work already happened.
- **Keep the gated checks fast, and put slow ones behind a flag.** `hachi-runtime` gates on its
  millisecond checks and hides its composed protocol run behind `--full` (that run passes, but
  takes about six minutes — the honest sumcheck prover dominates), with `--timing` for per-check
  costs.

### Interpreted checks in `ArkLibTest`

A few small runtime checks live beside the compile-time examples they belong to. The security
tests for private coins, NARG, NARG zero knowledge, the legacy NARG bridge, IP soundness, and
state-restoration soundness each define a `main` that runs their oracle-routing and query-log
checks. `validate.sh` finds every `ArkLibTest` file that defines `main` and runs it with
`lake env lean --run`, after `lake test` has built the modules. These runs use the interpreter and
link nothing, so they are not part of the `native_build` timing command. Keep them to fast
checks of observable behaviour; anything slow belongs in a compiled target above.

## Optional Direct Commands

You can still run the underlying pieces directly when debugging a specific issue:

```bash
lake build
lake exe toyproblem-runtime
lake exe hachi-runtime
lake exe sumcheck-runtime
lake exe fri-extractor-runtime
lake exe plonk-runtime
lake env lean --run ArkLibTest/Security/PrivateCoins.lean
./scripts/check-imports.sh
uv run --no-project --python 3.12 python ./scripts/check-docs-integrity.py
uv run --no-project --python 3.12 python ./scripts/kb/lint.py
./scripts/test-axiomsweep.sh
lake exe axiomsweep --check
```

If you specifically need to regenerate `ArkLib.lean`, use:

```bash
./scripts/update-lib.sh
```

If blueprint output matters and `leanblueprint` is missing:

```bash
uv tool install --python 3.12 leanblueprint
```

## CI Mapping

- [`../../.github/workflows/ci.yml`](../../.github/workflows/ci.yml)
  runs the timing-enabled main build on PRs, merge groups, pushes to `main`, and a nightly
  schedule. It builds incrementally from the latest `main` build (see
  [Build Cache](#build-cache)), times the library build, the native build, and the
  `./scripts/validate.sh` path, runs the
  source trust inventory plus axiom-sweep fixture matrix and library regression baseline
  (all axiom verdicts enforcing). A separate read-only job renders the blueprint without Lean
  caches. The required build explicitly checks rendering success and validates the generated
  declarations against its existing `ArkLibBlueprint` build, then reuses the Lean build for
  API-documentation generation on main pushes. The PR-head jobs have read-only contents
  permission; on pushes, a separate job deploys its generated static-site artifact with
  Pages/OIDC permission. It uploads timing artifacts consumed by the trusted
  [`../../.github/workflows/build-timing-report.yml`](../../.github/workflows/build-timing-report.yml)
  workflow, which renders the report and posts it on the PR.

  The build job installs uv before it runs `validate.sh`, which includes the PR checker tests.
- [`../../.github/workflows/interaction.yml`](../../.github/workflows/interaction.yml)
  provides focused compilation and zero-warning checks for typed Interaction production and
  acceptance modules. It also runs on feature-base stacked PRs. Its read-only job restores,
  but never saves, the dependency and build caches and does not retain checkout credentials. Passing
  this check does not waive the full validation/axiom gate for the eventual `main` target.
- [`../../.github/workflows/check-imports.yml`](../../.github/workflows/check-imports.yml)
  checks that `ArkLib.lean` matches the tracked source tree.
- [`../../.github/workflows/docs-integrity.yml`](../../.github/workflows/docs-integrity.yml)
  checks that `AGENTS.md` exists and local markdown links resolve.
- [`../../.github/workflows/pr-checks.yml`](../../.github/workflows/pr-checks.yml)
  runs on each pull request, also on a stacked pull request. It checks the pull request title
  with `scripts/check-pr-title.py`. It also runs `scripts/check-writing.py` on the changed prose
  and on the description. Both jobs report warnings only.
  This workflow is advisory, not a required merge check. It has no merge-queue or manual-dispatch
  trigger. Findings do not block a merge. Tool or configuration errors still fail the job.
  Prose findings also appear in the job summary, including those beyond the annotation display limit.
- [`../../.github/workflows/kb-generated.yml`](../../.github/workflows/kb-generated.yml)
  regenerates KB indexes and missing cited-paper stubs nightly and after pushes to `main` that
  change the bibliography, KB papers or sources, or the KB scripts. It updates one rolling PR from
  the `automation/kb-generated` branch and enables auto-merge on it.
- [`../../.github/workflows/summary.yml`](../../.github/workflows/summary.yml) posts an automated
  summary on each opened or updated PR, and
  [`../../.github/workflows/review.yml`](../../.github/workflows/review.yml) runs an automated
  review when a maintainer comments `/review` on a PR.
- [`../../.github/workflows/update.yml`](../../.github/workflows/update.yml) checks for new Lean
  and Mathlib releases every seven days and opens an update PR or issue for each, and
  [`../../.github/workflows/release-tag.yml`](../../.github/workflows/release-tag.yml) tags a
  release when `lean-toolchain` changes on `main`.

CI, import, and docs-integrity checks run automatically on pull requests, including those targeting
a feature branch. A stacked PR does not require manual dispatch only because its base is not `main`.

The KB bot creates its PR with `GITHUB_TOKEN`. GitHub does not start the ordinary PR workflows
for that token-created event. If the bot PR has no checks, dispatch the existing workflows on its
published head branch:

```bash
review_branch=automation/kb-generated
gh workflow run ci.yml --ref "$review_branch"
gh workflow run check-imports.yml --ref "$review_branch"
gh workflow run docs-integrity.yml --ref "$review_branch"
gh run list --branch "$review_branch" --event workflow_dispatch \
  --json workflowName,headSha,status,conclusion,url
```

Confirm that each run's `headSha` matches the reviewed commit. Record the run URLs with the
validation evidence. Dispatch can also recover checks missing from an ordinary PR.
The Pages publisher runs only on push events. Manual dispatch does not replace local validation,
required reviews, or eventual merge-queue checks.

Pull requests enter GitHub's merge queue after their normal review and required checks pass. The
queue creates a temporary integration ref containing the queued changes on current `main`; the CI,
import, and docs-integrity workflows run again on that `merge_group` ref before GitHub may merge it.
The CI validation path includes the Lean-native source-policy gate. PR-only timing comparisons and
comments remain attached to the ordinary PR run and are intentionally skipped for merge groups,
which do not carry a pull-request payload.

## Build Cache

CI keeps two caches. The dependency cache holds `.lake/packages` and is keyed by
`lake-manifest.json` and `lean-toolchain`. The build cache holds ArkLib's own `.lake/build`; every
`main` run saves one, and every run restores the newest. Lake decides what to rebuild from content
hashes of each module's source and imports, so a restored build is only a starting point: a PR
rebuilds the modules it changed and everything that imports them, and nothing else. Lake stores
each module's messages in its trace, so warnings from modules it does not rebuild are replayed and
the warning budgets still see them.

Only `main` saves caches. Pull request and merge-queue runs restore them and discard their own
build, so untrusted code never publishes an artifact another run loads, and the repository's 10 GB
cache budget holds `main` builds only. For the same reason a push to `main` waits for the running
`main` build instead of cancelling it.

The nightly scheduled run, and a manual run with `clean_build` set, skips the build cache and
builds from scratch. That keeps an absolute build-time trend and checks that nothing passes only
because of stale cached output.

## Manual Timing Helper

If you need to reproduce the timing workflow locally, the same helper script can
capture a measurement and render a report:

```bash
export BUILD_TIMING_LOG_DIR=/tmp/build-timing
bash scripts/build_timing_report.sh run library_build /tmp/build-timing/results.jsonl -- \
  bash -eo pipefail -c 'lake build'
bash scripts/build_timing_report.sh run native_build /tmp/build-timing/results.jsonl -- \
  bash -eo pipefail -c 'lake build toyproblem-runtime hachi-runtime sumcheck-runtime fri-extractor-runtime plonk-runtime lint-style'
bash scripts/build_timing_report.sh run test_path /tmp/build-timing/results.jsonl -- \
  bash -eo pipefail -c './scripts/validate.sh'
bash scripts/build_timing_report.sh render /tmp/build-timing/results.jsonl
```

Read the rows in that order, because they share one tree and each leaves it warmer:

- `library_build` is `lake build` on whatever the build cache left: the changed modules and their
  importers, or everything when no cache was restored.
- `native_build` carries the `.c.o` chain that the compiled executables link — currently
  `toyproblem-runtime`, `hachi-runtime`, `sumcheck-runtime`, `fri-extractor-runtime`,
  `plonk-runtime`, and `lint-style`.
  It is the row that swings on `.lake` cache state, so a dependency bump shows its cost here. **Adding a compiled executable to
  `validate.sh` means
  adding it to this command too**, or its link cost lands in `test_path` instead.
- `test_path` is therefore the cost of the validation gate itself on an already-built project,
  not of a cold `./scripts/validate.sh`. CI passes no flags, so `--docs`, `--site` and
  `--axioms` never appear in it.

A row whose measurement could not be taken renders as `measurement failed`, not as a missing row.

Wall time of an incremental build depends on how much the change invalidated, so it is not
comparable across PRs. The per-module comparison is. Lake prints `Built <module> (<time>)` exactly
for the modules it rebuilt, and `scripts/module_times.py` keeps a table of the latest such time
for every module in `.lake/build/arklib-module-times.json`, which travels with the build cache.
The report compares each rebuilt module against that table, and the table's sum before and after
the run estimates clean-build compile time without running a clean build. Module times are printed
with the precision Lake reported (`22`, `3.5`, `0.770`); Lake emits whole seconds above 10s.

Timing artifacts include the PR head, actual measured checkout (normally GitHub's synthetic PR
merge commit), exact base, dependency-manifest hash, exact/fallback cache state, and runner
image/version. Reports show both wall time and CPU work (`user + sys`). Movement in both suggests
changed compilation work or runner speed; wall-only movement more often indicates scheduling or I/O
contention. These diagnostics improve attribution, but one hosted-runner sample is still not a
performance verdict. Per-file rows are leads to remeasure, not blocking regression claims.
