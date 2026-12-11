module

/- Fixture for the umbrella's long-file exemption. `scripts/test-lint-plugin.sh` elaborates it
as the module `ArkLib`, and `lake exe lint-style --self-test` lints it as `ArkLib.lean`. -/

public import Mathlib.Tactic.Linter.Style

-- Rejected: the first of two copies of the exemption.
set_option linter.style.longFile 0
set_option linter.style.longFile 0
