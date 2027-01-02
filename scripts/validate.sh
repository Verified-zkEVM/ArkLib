#!/usr/bin/env bash

# Recommended convenience wrapper for routine local validation in ArkLib.

set -euo pipefail

REPO_ROOT="$(git rev-parse --show-toplevel)"
cd "$REPO_ROOT"

run_docs=0
run_site=0
run_axioms=0

usage() {
  cat <<'EOF'
Usage: ./scripts/validate.sh [--lint] [--docs] [--site] [--axioms]

Default checks:
  - lake build
  - lake test (ArkLibTest compile-time acceptance clients)
  - lake exe lint-style
  - ./scripts/test-lint-plugin.sh
  - lake exe toyproblem-runtime
  - lake exe hachi-runtime
  - lake exe sumcheck-runtime
  - lake exe fri-extractor-runtime
  - lake exe plonk-runtime
  - lake exe binius64-runtime scripts/binius64/smoke.jsonl
  - lake env lean --run on every ArkLibTest file that defines `main`
  - fail on non-`sorry` warnings under ArkLib/
  - ./scripts/test-retiredsweep.sh and lake exe retiredsweep --require-empty
  - ./scripts/test-universe-rule.sh and lake exe universe-rule
  - ./scripts/check-imports.sh
  - uv run --no-project --python 3.12 python ./scripts/test-legacy-imports.py
  - uv run --no-project --python 3.12 python ./scripts/check-legacy-imports.py
  - uv run --no-project --python 3.12 python ./scripts/check-kernel-bypass.py
  - ./scripts/test-build-timing-report.sh
  - uv run --no-project --python 3.12 python ./scripts/check-docs-integrity.py
  - uv run --no-project --python 3.12 python ./scripts/test-pr-checks.py
  - uv run --no-project --python 3.12 python ./scripts/test-pr-scope.py
  - uv run --no-project --python 3.12 python ./scripts/kb/lint.py

Optional checks:
  --lint    Deprecated compatibility flag; style linting is always enforced
  --docs    Run DISABLE_EQUATIONS=1 lake build ArkLib:docs in docbuild/
  --site    Run ./scripts/build-web.sh (implies --docs)
  --axioms  Test the axiomsweep tool, then run the zero-debt axiom/sorry gate
EOF
}

for arg in "$@"; do
  case "$arg" in
    --lint)
      echo "NOTE: --lint is no longer needed; Lean source style is checked by default."
      ;;
    --docs)
      run_docs=1
      ;;
    --site)
      run_docs=1
      run_site=1
      ;;
    --axioms)
      run_axioms=1
      ;;
    -h|--help)
      usage
      exit 0
      ;;
    *)
      echo "ERROR: Unknown flag: $arg" >&2
      usage >&2
      exit 1
      ;;
  esac
done

if ! command -v uv >/dev/null 2>&1; then
  echo "ERROR: uv is required. See CONTRIBUTING.md for Python setup." >&2
  exit 1
fi

build_log="$(mktemp "${TMPDIR:-/tmp}/arklib-validate-build.XXXXXX")"
cleanup() {
  rm -f "$build_log"
}
trap cleanup EXIT

echo "# Building project"
# When many modules fetch the lint plugin at once, Lake can link it several times in parallel, and
# one link can fail (leanprover/lean4#16874). Building it alone first avoids the race.
lake build ArkLibLintPlugin:shared
lake build 2>&1 | tee "$build_log"

echo ""
echo "# Building compile-time acceptance clients"
lake test 2>&1 | tee -a "$build_log"

echo ""
echo "# Checking ArkLibTest warning budget"
uv run --no-project --python 3.12 python ./scripts/check-warning-log.py "$build_log" \
  --path-prefix ArkLibTest/ \
  --label "ArkLibTest warnings (including admissions)"

echo ""
echo "# Checking ArkLib warning budget"
uv run --no-project --python 3.12 python ./scripts/check-warning-log.py "$build_log" \
  --path-prefix ArkLib/ \
  --exclude-substring 'declaration uses `sorry`' \
  --label 'ArkLib non-sorry warnings'

echo ""
echo "# Checking native probability retirement"
./scripts/test-retiredsweep.sh
lake exe retiredsweep --require-empty

echo ""
echo "# Checking the universe rule on Interaction and Relation"
./scripts/test-universe-rule.sh
lake exe universe-rule

echo ""
echo "# Running Lean-native source-policy gate"
if [[ "${GITHUB_ACTIONS:-}" == "true" ]]; then
  lake exe lint-style --github
else
  lake exe lint-style
fi

echo ""
echo "# Testing build-time source-policy plugin"
./scripts/test-lint-plugin.sh

echo ""
echo "# Running toy-problem compiled runtime checks"
lake exe toyproblem-runtime

echo ""
echo "# Running nonrecursive-Hachi compiled runtime checks"
# Default target only: the composed opening run (`--full`) is dominated by the honest sumcheck
# prover and is far too slow to gate on. See scripts/HachiRuntime.lean.
lake exe hachi-runtime

echo ""
echo "# Running computable Sumcheck runtime checks"
lake exe sumcheck-runtime

echo ""
echo "# Running measured FRI extractor runtime checks"
lake exe fri-extractor-runtime

echo ""
echo "# Running PLONK protocol-block runtime checks"
lake exe plonk-runtime

echo ""
echo "# Running Binius64 replay smoke check"
lake exe binius64-runtime scripts/binius64/smoke.jsonl

echo ""
echo "# Running interpreted ArkLibTest runtime checks"
# A test file that defines `main` executes its checks, such as oracle routing and query logging,
# in the interpreter against the modules `lake test` built. Nothing is linked, so CI's native
# build step does not list these files. Discovery keeps a new runtime test from being skipped.
runtime_tests=()
while IFS= read -r test_file; do
  runtime_tests+=("$test_file")
done < <(git ls-files -z 'ArkLibTest/*.lean' | xargs -0 grep -l '^def main' | sort)
if (( ${#runtime_tests[@]} == 0 )); then
  echo "ERROR: found no ArkLibTest file that defines main" >&2
  exit 1
fi
for test_file in "${runtime_tests[@]}"; do
  echo "lake env lean --run $test_file"
  lake env lean --run "$test_file"
done

echo ""
echo "# Checking umbrella imports"
./scripts/check-imports.sh

echo ""
echo "# Testing and checking legacy imports"
uv run --no-project --python 3.12 python ./scripts/test-legacy-imports.py
uv run --no-project --python 3.12 python ./scripts/check-legacy-imports.py

echo ""
echo "# Checking for kernel-check bypasses"
uv run --no-project --python 3.12 python ./scripts/check-kernel-bypass.py

echo ""
echo "# Testing build timing report fixtures"
./scripts/test-build-timing-report.sh

echo ""
echo "# Checking docs integrity"
uv run --no-project --python 3.12 python ./scripts/check-docs-integrity.py

echo ""
echo "# Testing the pull request scripts"
uv run --no-project --python 3.12 python ./scripts/test-pr-checks.py
uv run --no-project --python 3.12 python ./scripts/test-pr-scope.py

echo ""
echo "# Checking knowledge base"
uv run --no-project --python 3.12 python ./scripts/kb/lint.py

if (( run_axioms )); then
  echo ""
  echo "# Testing the axiom sweep tool against its fixture matrix"
  ./scripts/test-axiomsweep.sh
  echo ""
  echo "# Checking that no declaration depends on sorry or a non-standard axiom"
  # VCVio's FFI C sources live in git submodules that Lake does not fetch,
  # and every root-package executable links them.
  if [ -e .lake/packages/VCVio/.git ]; then
    git -C .lake/packages/VCVio submodule update --init --recursive --quiet
  fi
  lake exe axiomsweep --check
fi

if (( run_docs )); then
  echo ""
  echo "# Building API docs"
  # doc-gen4 reads the bibliography from the docbuild package, as in CI's docgen-action.
  mkdir -p docbuild/docs && cp blueprint/src/references.bib docbuild/docs/references.bib
  (cd docbuild && MATHLIB_NO_CACHE_ON_UPDATE=1 lake update Arklib &&
    DISABLE_EQUATIONS=1 lake build ArkLib:docs)
fi

if (( run_site )); then
  echo ""
  echo "# Building website and blueprint outputs"
  ./scripts/build-web.sh
fi

echo ""
echo "All requested validation checks passed."
