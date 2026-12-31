# ArkLib Agent Guide

Lean 4 formalization of SNARK-related theory, interactive oracle reductions, and proof systems.
Start with [`README.md`](README.md) for the project overview.

`AGENTS.md` is the canonical root guide.

## Fast Start

1. For a routine check, start with `./scripts/validate.sh`. Run it in full before you commit or
   push. It rejects non-`sorry` warnings in `ArkLib/` and `ArkLibTest/`, and it runs the
   Lean-native source-policy gate. It also runs `lake test` and rejects all test warnings.
2. On a cold clone, run `lake exe cache get` first.
3. If you add, rename, or delete files under `ArkLib/`, `git add` new paths before validation.
4. For docstring or docs work, `./scripts/validate.sh --docs` is a convenient add-on check.
5. Only build site or blueprint output when touching `blueprint/` or `home_page/`:
   `./scripts/validate.sh --site`.
6. When you change proofs, or anything that must stay axiom-clean, run
   `./scripts/validate.sh --axioms`. It first certifies the sweep tool against its fixture matrix
   (`./scripts/test-axiomsweep.sh`). Then it runs the zero-debt gate.

   You can open a PR with unfinished proofs, but nothing that depends on `sorryAx` may merge into
   `main`. A result whose proof is still open is tracked as an issue and merges once it is
   proved. The gate has no allowlist. See [`scripts/README.md`](scripts/README.md).

## Where To Work

- `ArkLib/Data/` - reusable math, coding theory, polynomials, and probability.
- `ArkLibTest/` - compile-time acceptance examples and regression tests. Run them with `lake test`.
- `ArkLib/Interactive/` - the interaction layer: interaction-tree protocols and their security
  theory. It is meant to replace the legacy layer ([`README.md`](README.md#two-layers)).
- `ArkLib/OracleReduction/` - the legacy layer: IOR abstractions and security theory.
- `ArkLib/ProofSystem/` - protocol formalizations built on the core.
- `ArkLib/OracleReduction/InteractiveProof/` - interactive-proof security using the legacy protocol representation.
- `ArkLib/NonInteractiveArgument/` - protocol-independent NARG games.
- `ArkLib/OracleReduction/NARG/` - legacy NARG adapters.
- `ArkLib/Interactive/FiatShamir/` - canonical and duplex-sponge Fiat–Shamir transforms.
- `ArkLib/Security/` - shared security games and private-coin operations.
- `ArkLib/Commitments/` - commitments and opening arguments.
- `ArkLib/ToCompPoly/` - bridges to CompPoly's computable representations.
- `ArkLib/ToMathlib/` - local extensions intended for Mathlib.
- `docs/design/` - normative architecture of the interaction layer.
- `docs/kb/` - paper knowledge base: paper pages, concepts, and audits.
- `blueprint/src/` - blueprint TeX chapters and the bibliography (`references.bib`).
- `scripts/` - repo utilities.

## Guardrails

- Lean defaults: `autoImplicit = false`. Source files must remain at or below 1500 lines. The
  generated umbrella `ArkLib.lean` is the one exception: like `Mathlib.lean`, it imports every
  module, and `./scripts/update-lib.sh` ends it with `set_option linter.style.longFile 0`. Both
  source-policy gates hardcode this case, in the umbrella only. Neither gate reads a waiver file or
  setting.
- Configurable source-policy exceptions and linter suppressions are not supported. Fix the source
  or improve the linter with a repository-wide, tested policy change.
- `ArkLib.lean` is generated. Do not edit it by hand.
- Every file under `ArkLib/` uses Lean's module system (issue #795): `module`, `public import`,
  `@[expose] public section`. A new file must follow the same shape. `lake build` rejects a
  classic file, because the generated root imports every file as a module. `ArkLibTest/` stays
  classic on purpose. The conventions and an error-to-fix table are in
  [`docs/wiki/module-system.md`](docs/wiki/module-system.md).
- Edit source, not derived output such as `.lake/`, `blueprint/web/`, `blueprint/print/`,
  `dependency_graphs/`, or `home_page/docs/`.
- `main` carries no admitted proof debt: no declaration under `ArkLib/` depends on `sorryAx`.
  Any `sorry` in a diff is new.
- New declarations may depend only on a subset of `propext`, `Classical.choice`, and `Quot.sound`.
  Do not add custom axioms or native-compiler trust dependencies.
- Do not raise elaboration budgets: `set_option maxHeartbeats`, `maxRecDepth` and
  `synthInstance.*` are rejected by the source-policy gate, as are the `linter`, `pp`, `profiler`
  and `trace` option families. Make a slow proof cheaper instead.
- No backward-compatibility guarantees: if you rename or remove a declaration, update every caller
  in the same PR. Avoid `@[deprecated]` aliases. Add one only with a concrete reason. See
  [`CONTRIBUTING.md`](CONTRIBUTING.md#compatibility-policy).
- Make definitions computable wherever possible. Protocols and program/value-computing APIs must
  be executable, with code-generation and runtime evidence. Document concrete blockers for purely
  mathematical noncomputable views. See [`CONTRIBUTING.md`](CONTRIBUTING.md#computability) and
  [`make-computable.md`](docs/skills/make-computable.md).
- Prefer proof scripts that expose the key mathematical steps and compose predictably. Broad
  automation is welcome when it closes a well-scoped goal quickly and the proof stays easy to read.
  For a slow proof, profile first. Then narrow imports, local hypotheses, simp sets, or automation
  rules, or move a recurring argument into its owner layer. Do not mechanically expand a short, stable terminal
  `simp` into a brittle `simp only` list.
- Before drafting or revising prose, use [write-technical-prose.md](docs/skills/write-technical-prose.md).
  Apply it to documentation, comments, docstrings, commit messages, PR and issue text, and review
  comments. Use the guide's advice to improve unclear prose within the requested scope.
  Leave clear, correct text alone, even when the checker reports a suggestion.
- Before you open a pull request, follow [`make-pr-ready.md`](docs/skills/make-pr-ready.md). Complete
  the [pull request template](.github/pull_request_template.md) and claim only what the code
  proves.
- If a PR changes commands, repo structure, generated outputs, or the blueprint/citation
  workflow, update the matching page in [`docs/wiki/`](docs/wiki/README.md) in the same PR.
- Promote recurring agent learnings into [`docs/wiki/`](docs/wiki/README.md). Do not keep stable
  guidance only in temporary notes.

## Deeper Docs

- [`docs/wiki/README.md`](docs/wiki/README.md) - hub and maintenance rules.
- [`docs/skills/README.md`](docs/skills/README.md) - reusable cross-cutting workflows.
- [`docs/wiki/quickstart.md`](docs/wiki/quickstart.md) - commands and validation.
- [`docs/wiki/repo-map.md`](docs/wiki/repo-map.md) - structure and module routing.
- [`docs/wiki/generated-files.md`](docs/wiki/generated-files.md) - source-of-truth rules for
  derived outputs.
- [`docs/wiki/blueprint-and-citations.md`](docs/wiki/blueprint-and-citations.md) - blueprint,
  references, and citations.
- [`docs/design/README.md`](docs/design/README.md) - interaction-layer architecture and its
  implementation plan.
- [`docs/kb/README.md`](docs/kb/README.md) - paper knowledge base.
- [`docs/wiki/writing.md`](docs/wiki/writing.md) - the writing guide. Its rules are advice.
- [Readable Components](CONTRIBUTING.md#readable-components) shows how to make Lean relations
  easier to read by naming the parts of a tuple.

## Canonical Project Docs

- [`README.md`](README.md) - project overview.
- [`CONTRIBUTING.md`](CONTRIBUTING.md) - the contribution process, pull request and merge
  requirements, style, naming, docstrings, and citations.
- [`ROADMAP.md`](ROADMAP.md) - status: what is complete, in progress, and planned.
- [`BACKGROUND.md`](BACKGROUND.md) - background theory and references, and how ArkLib's
  oracle reductions compare with the literature.
