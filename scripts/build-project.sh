#!/usr/bin/env bash

# Compile-only helper. For the recommended routine validation wrapper, use ./scripts/validate.sh.

set -euo pipefail

REPO_ROOT="$(git rev-parse --show-toplevel)"
cd "$REPO_ROOT"

echo "# Building project"
# When many modules fetch the lint plugin at once, Lake can link it several times in parallel, and
# one link can fail (leanprover/lean4#16874). Building it alone first avoids the race.
lake build ArkLibLintPlugin:shared
lake build
