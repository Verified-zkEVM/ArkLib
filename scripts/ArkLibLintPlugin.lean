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

/-- The umbrella's long-file exemption, exactly as `scripts/update-lib.sh` writes it. -/
private def umbrellaLongFileCommand : String := "set_option linter.style.longFile 0"

/-- Whether `stx` is the one option command this plugin accepts: the umbrella's long-file
exemption `set_option linter.style.longFile 0`.

`ArkLib.lean` imports every ArkLib module, so it outgrows the 1500-line limit that
`lakefile.toml` sets for Mathlib's `linter.style.longFile`. Mathlib's linter skips its own
umbrella with `if (← getMainModule) == `Mathlib then return`, and this case gives ArkLib's
umbrella the same exemption. `scripts/update-lib.sh` writes the command as the umbrella's last
line, and `scripts/check-imports.sh` pins the whole umbrella to the generator's output.

The case is hardcoded on purpose. The caller passes only the module's last command, and this check
adds four conditions. The main module must be `ArkLib`. The command must be a `set_option` command.
The source must end with a newline, then exactly `umbrellaLongFileCommand`, then a final newline.
The command must span exactly that text. The source comparison rejects other spellings of the
same option, such as `«linter».style.longFile`, extra spaces or a trailing comment. Since nothing
follows the command, it cannot be a `set_option ... in` form. The plugin rejects an earlier or
repeated copy of the command like any other linter option, because that copy is not the last
command.

The comparison reads the source from Lean's file map. Lean converts CRLF line endings to LF before
it builds that map, and the plugin therefore compares the final span of the normalized input. The
text gate in `lake exe lint-style` rejects CRLF bytes on disk (`ERR_WIN`), and
`scripts/check-imports.sh` compares the umbrella's bytes with the generator's LF output.

The plugin checks the module name, not the source path. Lake ties the module `ArkLib` to
`ArkLib.lean` at the package root: a library build compiles this module from no other file. A
manual `lean -R <dir> <dir>/ArkLib.lean` can give another file the module name `ArkLib`, and
`scripts/test-lint-plugin.sh` relies on this to test the exemption. Such a run produces no library
module. The text gate separately requires the path `ArkLib.lean`. -/
private def isUmbrellaLongFileExemption (mainModule : Name) (source : String) (stx : Syntax) :
    Bool :=
  match stx.getPos?, stx.getTailPos? with
  | some start, some stop =>
    let finalLine := umbrellaLongFileCommand ++ "\n"
    mainModule == `ArkLib && stx.isOfKind ``Lean.Parser.Command.set_option &&
      source.endsWith ("\n" ++ finalLine) &&
      start.byteIdx + finalLine.toUTF8.size == source.toUTF8.size &&
      stop.byteIdx + 1 == source.toUTF8.size
  | _, _ => false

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
    let source := (← getFileMap).source
    for h : i in [:commands.size] do
      let command := commands[i]
      if i + 1 == commands.size && isUmbrellaLongFileExemption mainModule source command then
        continue
      for (location, message) in collectSuppressions command #[] do logErrorAt location message

initialize addModuleLinter suppressionLinter

end ArkLib.LintStyle
