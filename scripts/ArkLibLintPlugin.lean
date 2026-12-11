/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

import Lean.Elab.Command

/-!
# ArkLib build-time source-policy plugin

This plugin rejects linter suppressions and retired probability notation in each ArkLib module. Inspecting the
actual syntax tree is important: terms inside extensible interpolated strings are active syntax,
while identical text in comments and ordinary strings is inert.

The only accepted option command is the generated umbrella's long-file exemption; see
`isUmbrellaLongFileExemption`.
-/

open Lean Elab Command

namespace ArkLib.LintStyle

private def setOptionName? : Syntax → Option Name
  | `(command| set_option $name:ident $_value) => some name.getId
  | `(set_option $name:ident $_value in $_term) => some name.getId
  | `(tactic| set_option $name:ident $_value in $_tactic) => some name.getId
  | _ => none

private def forbiddenOptionRoot? (name : Name) : Option Name :=
  let root := name.getRoot
  if [`linter, `pp, `profiler, `trace].contains root then some root else none

/-- Whether `stx` is the one option command this plugin accepts: the top-level command
`set_option linter.style.longFile 0` in the main module `ArkLib`.

`ArkLib.lean` imports every ArkLib module, so it outgrows the 1500-line limit that
`lakefile.toml` sets for Mathlib's `linter.style.longFile`. Mathlib's linter skips its own
umbrella with `if (← getMainModule) == `Mathlib then return`, and this case gives ArkLib's
umbrella the same exemption. `scripts/update-lib.sh` writes the command as the umbrella's last
line, and `scripts/check-imports.sh` pins the whole umbrella to the generator's output.

The case is hardcoded on purpose: the caller applies it only to top-level commands, so the
`set_option ... in` forms never match. The option name must be exactly `linter.style.longFile`
and the value must be the literal `0`. Every other option stays forbidden in the umbrella, and
this command stays forbidden in every other module. -/
private def isUmbrellaLongFileExemption (mainModule : Name) : Syntax → Bool
  | `(command| set_option $name:ident $value:num) =>
    mainModule == `ArkLib && name.getId == `linter.style.longFile &&
      value.raw.isLit? numLitKind == some "0"
  | _ => false

private def isNoLintAttribute (stx : Syntax) : Bool :=
  stx.getKind == `Batteries.Tactic.Lint.nolint

private def retiredProbabilityToken? : Syntax → Option String
  | .atom _ token =>
    if token == "$ᵖ" || token.startsWith "Pr_{" || token.startsWith "Pr[" ||
        token.startsWith "𝒮[" then some token else none
  | _ => none

private partial def collectSuppressions (stx : Syntax) (acc : Array (Syntax × MessageData)) :
    Array (Syntax × MessageData) := Id.run do
  let mut result := acc
  if let some token := retiredProbabilityToken? stx then
    result := result.push (stx,
      m!"Retired probability notation `{token}`; use native event probabilities, measures, and uniform sampling")
  if let some name := setOptionName? stx then
    if let some root := forbiddenOptionRoot? name then
      result := result.push (stx,
        m!"Forbidden `set_option {root}.*`; fix the source instead of changing or suppressing the linter")
  if isNoLintAttribute stx then
    result := result.push (stx, m!"`@[nolint]` suppressions are forbidden; fix the declaration")
  for child in stx.getArgs do
    result := collectSuppressions child result
  return result

private def suppressionLinter : ModuleLinter where
  run commands := do
    let mainModule ← getMainModule
    for command in commands do
      if isUmbrellaLongFileExemption mainModule command then continue
      for (location, message) in collectSuppressions command #[] do logErrorAt location message

initialize addModuleLinter suppressionLinter

end ArkLib.LintStyle
