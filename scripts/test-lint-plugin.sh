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

# The umbrella fixtures are elaborated as the module `ArkLib`: each is copied to `<dir>/ArkLib.lean`
# and `-R <dir>` derives the module name from that path. Every rejected fixture must report exactly
# one error, the forbidden-option error on line 9; the rest of each fixture must elaborate. In
# `DuplicateZero` the plugin accepts the second copy, which is the module's exact last line, and
# rejects only the first copy.
umbrella_fixtures="scripts/LintStyleFixtures/Umbrella"
long_file_limit="-Dweak.linter.style.longFile=1500"

elaborate_as() {
  local module_path="$1" source="$2" root="$fixture_tmp/root-$RANDOM-$RANDOM"
  mkdir -p "$(dirname "$root/$module_path")"
  cp "$source" "$root/$module_path"
  lake env lean --plugin="$plugin_path" "$long_file_limit" -R "$root" "$root/$module_path"
}

expect_one_option_error() {
  local log="$1" label="$2"
  if [[ "$(grep -Fc ': error: ' "$log")" -ne 1 ]] ||
      ! grep -Fq ':9:0: error: Forbidden `set_option linter.*`' "$log"; then
    echo "ERROR: $label: expected exactly one error, the forbidden-option error on line 9" >&2
    cat "$log" >&2
    exit 1
  fi
}

if ! elaborate_as ArkLib.lean "$umbrella_fixtures/Accepted.lean" \
    >"$fixture_tmp/accepted.log" 2>&1 || [[ -s "$fixture_tmp/accepted.log" ]]; then
  echo "ERROR: source-policy plugin did not accept the umbrella's long-file exemption cleanly" >&2
  cat "$fixture_tmp/accepted.log" >&2
  exit 1
fi

if elaborate_as ArkLib/Ordinary.lean "$umbrella_fixtures/Accepted.lean" \
    >"$fixture_tmp/ordinary.log" 2>&1; then
  echo "ERROR: source-policy plugin accepted the long-file exemption outside the umbrella" >&2
  exit 1
fi
expect_one_option_error "$fixture_tmp/ordinary.log" "ArkLib.Ordinary"

for fixture in NonFinalZero DuplicateZero ScopedZero QuotedZero SpacedZero CommentedZero \
    OtherValue OtherLinter; do
  if elaborate_as ArkLib.lean "$umbrella_fixtures/$fixture.lean" \
      >"$fixture_tmp/$fixture.log" 2>&1; then
    echo "ERROR: source-policy plugin accepted umbrella fixture $fixture" >&2
    exit 1
  fi
  expect_one_option_error "$fixture_tmp/$fixture.log" "$fixture"
done

# Over-limit control: pad the accepted umbrella past 1500 lines. Mathlib's linter must warn
# without the final exemption and stay silent with it.
{ sed '$d' "$umbrella_fixtures/Accepted.lean"; printf '\n%.0s' $(seq 1500); } \
  >"$fixture_tmp/long-without-zero.lean"
{ cat "$fixture_tmp/long-without-zero.lean"; tail -n 1 "$umbrella_fixtures/Accepted.lean"; } \
  >"$fixture_tmp/long-with-zero.lean"
if ! elaborate_as ArkLib.lean "$fixture_tmp/long-without-zero.lean" \
    >"$fixture_tmp/long-without-zero.log" 2>&1 ||
    ! grep -Fq 'lines long, but the limit is 1500' "$fixture_tmp/long-without-zero.log"; then
  echo "ERROR: the over-limit control without the exemption did not elaborate with a warning" >&2
  cat "$fixture_tmp/long-without-zero.log" >&2
  exit 1
fi
if ! elaborate_as ArkLib.lean "$fixture_tmp/long-with-zero.lean" \
    >"$fixture_tmp/long-with-zero.log" 2>&1 || [[ -s "$fixture_tmp/long-with-zero.log" ]]; then
  echo "ERROR: the over-limit umbrella with the exemption was not accepted cleanly" >&2
  cat "$fixture_tmp/long-with-zero.log" >&2
  exit 1
fi

echo "ArkLib source-policy plugin fixtures passed"
