/-
Copyright (c) 2024-2025 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/
module

public import ArkLib.Security.DuplexSponge.Sponge

/-!
# Overwrite-mode duplex sponge: legacy module path

This module only re-exports `ArkLib.Security.DuplexSponge.Sponge`, which owns the sponge. It is
kept only so that the existing link in `docs/kb/papers/CO25.md` keeps resolving, and is to be
removed together with a link update to that page. No ArkLib module imports it.
-/
