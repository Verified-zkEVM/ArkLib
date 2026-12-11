module

public import Mathlib.Tactic.Linter.Style

/-!
Rejected option fixtures for the umbrella module `ArkLib`. Lint and elaborate this file with
`ArkLib` as its path and module name. Only the exact long-file exemption is accepted there.
-/

-- Another long-file limit, and another linter option.
set_option linter.style.longFile 2000
set_option linter.style.longLine false
