#!/usr/bin/env bash
set -euo pipefail

repo_root="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
cd "$repo_root"

fixture_tmp="$(mktemp -d)"
trap 'rm -rf "$fixture_tmp"' EXIT

lake exe lint-style --self-test

plugin_path="$(lake query ArkLibLintPlugin:shared)"
allowed="scripts/LintStyleFixtures/PluginAllowed.lean"
rejected="scripts/LintStyleFixtures/PluginRejected.lean"
guard_rejected="scripts/LintStyleFixtures/PluginGuardRejected.lean"

lake env lean --plugin="$plugin_path" "$allowed"

if lake env lean --plugin="$plugin_path" "$rejected" >"$fixture_tmp/rejected.log" 2>&1; then
  echo "ERROR: source-policy plugin accepted forbidden suppression fixtures" >&2
  exit 1
fi

for root in linter pp profiler trace; do
  grep -Fq "Forbidden \`set_option ${root}.*\`" "$fixture_tmp/rejected.log"
done
grep -Fq "\`@[nolint]\` suppressions are forbidden" "$fixture_tmp/rejected.log"
if [[ "$(grep -Fc '`@[nolint]` suppressions are forbidden' "$fixture_tmp/rejected.log")" -ne 2 ]]; then
  echo "ERROR: source-policy plugin did not reject both nolint attribute forms" >&2
  exit 1
fi

if lake env lean --plugin="$plugin_path" "$guard_rejected" >"$fixture_tmp/guard-rejected.log" 2>&1; then
  echo "ERROR: source-policy plugin errors were discarded by #guard_msgs" >&2
  exit 1
fi

grep -Fq 'Forbidden `set_option linter.*`' "$fixture_tmp/guard-rejected.log"
grep -Fq "\`@[nolint]\` suppressions are forbidden" "$fixture_tmp/guard-rejected.log"

if lake env lean --plugin="$plugin_path" scripts/LintStyleFixtures/PluginProbabilityRejected.lean \
    >"$fixture_tmp/probability-rejected.log" 2>&1; then
  echo "ERROR: source-policy plugin accepted retired probability notation" >&2
  exit 1
fi
for token in '$ᵖ' 'Pr_{' 'Pr[' '𝒮['; do
  grep -Fq "Retired probability notation \`$token\`" "$fixture_tmp/probability-rejected.log"
done

# `-R` sets the main module from the path: `ArkLib` for the umbrella fixtures, `ArkLib.Ordinary` for
# the ordinary module.
umbrella_root="scripts/LintStyleFixtures/Umbrella"
lake env lean --plugin="$plugin_path" -R "$umbrella_root" "$umbrella_root/ArkLib.lean"

if lake env lean --plugin="$plugin_path" -R "$umbrella_root" "$umbrella_root/ArkLib/Ordinary.lean" \
    >"$fixture_tmp/umbrella-ordinary.log" 2>&1; then
  echo "ERROR: source-policy plugin accepted the long-file exemption outside the umbrella" >&2
  exit 1
fi
grep -Fq ':9:0: error: Forbidden `set_option linter.*`' "$fixture_tmp/umbrella-ordinary.log"

umbrella_rejected_root="scripts/LintStyleFixtures/UmbrellaRejected"
if lake env lean --plugin="$plugin_path" -R "$umbrella_rejected_root" \
    "$umbrella_rejected_root/ArkLib.lean" >"$fixture_tmp/umbrella-rejected.log" 2>&1; then
  echo "ERROR: source-policy plugin accepted another option in the umbrella" >&2
  exit 1
fi
for line in 11 12; do
  grep -Fq ":${line}:0: error: Forbidden \`set_option linter.*\`" \
    "$fixture_tmp/umbrella-rejected.log"
done

echo "ArkLib source-policy plugin fixtures passed"
