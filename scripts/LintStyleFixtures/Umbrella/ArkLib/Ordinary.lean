module

/- Fixture: the generated umbrella's long-file exemption. The build plugin and
`lake exe lint-style` accept it only in the umbrella module `ArkLib`, path `ArkLib.lean`. -/

public import Mathlib.Tactic.Linter.Style

-- Like `Mathlib.lean`, this umbrella imports every module and has no length limit.
set_option linter.style.longFile 0
