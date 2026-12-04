/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chung Thai Nguyen, Yuxi Zheng, Michele Orrù
-/

import Lean

/-! Generate the public-import terminals for the ArkLib umbrella module. -/

open Lean

def main : IO Unit := do
  let output ← IO.Process.output { cmd := "git", args := #["ls-files", "--", "ArkLib/*.lean"] }
  if output.exitCode != 0 then
    throw <| IO.userError s!"git ls-files ArkLib failed: {output.stderr}"
  let paths := output.stdout.splitOn "\n" |>.filter (·.endsWith ".lean")
  let mut publiclyImported : List String := []
  for path in paths do
    let header ← Lean.parseImports' (← IO.FS.readFile path) path
    for imp in header.imports do
      if imp.isExported then
        publiclyImported := imp.module.toString :: publiclyImported
  let mut result := "module\n\n"
  for path in paths do
    let moduleName := (path.replace ".lean" "").replace "/" "."
    if !publiclyImported.contains moduleName then
      if ("public import " ++ moduleName).length > 100 then
        result := result ++ s!"public import\n  {moduleName}\n"
      else
        result := result ++ s!"public import {moduleName}\n"
  IO.print result
