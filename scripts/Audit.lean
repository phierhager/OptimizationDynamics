/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import Lean

/-!
# `lake exe audit`: axiom audit of the library

Usage: `lake exe audit [Root.Module ...]` (default: `OptimizationDynamics.All`).

Imports the given root modules and checks every declaration in `OptimizationDynamics` and the
pinned `FixedPointTheorems` dependency. Only `propext`, `Classical.choice` and `Quot.sound` are
allowed. This rejects `sorry` (`sorryAx`), `native_decide` (`Lean.ofReduceBool`) and
user-declared axioms *semantically*: it inspects the elaborated terms, so it cannot be fooled by
comments, strings, or macros. The library must be built first (`lake build`).
-/

open Lean

/-- The axioms a library declaration may depend on. -/
def allowedAxioms : NameSet :=
  NameSet.empty |>.insert ``propext |>.insert ``Classical.choice |>.insert ``Quot.sound

/-- Module prefixes audited in full, including the fixed-point dependency's auxiliary results. -/
def auditedPrefixes : Array Name := #[`OptimizationDynamics, `FixedPointTheorems]

/-- Entry point: exits with code 1 if any declaration uses a forbidden axiom. -/
unsafe def main (args : List String) : IO UInt32 := do
  let roots := if args.isEmpty then [`OptimizationDynamics.All] else args.map String.toName
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let env ← importModules (roots.map ({ module := · })).toArray {} (trustLevel := 1024)
    (loadExts := true)
  let ctx : Core.Context := { fileName := "<audit>", fileMap := default }
  let state : Core.State := { env }
  let (offenders, nDecls, nMods) ← Prod.fst <$> (Core.CoreM.toIO · ctx state) do
    let mut offenders : Array (Name × Name × Array Name) := #[]
    let mut nDecls := 0
    let mut nMods := 0
    for h : idx in [0:env.header.moduleNames.size] do
      let mod := env.header.moduleNames[idx]
      unless auditedPrefixes.any (·.isPrefixOf mod) do continue
      nMods := nMods + 1
      for decl in env.header.moduleData[idx]!.constNames do
        nDecls := nDecls + 1
        let bad := (← collectAxioms decl).filter (!allowedAxioms.contains ·)
        unless bad.isEmpty do
          offenders := offenders.push (mod, decl, bad)
    return (offenders, nDecls, nMods)
  if offenders.isEmpty then
    IO.println s!"audit: {nDecls} declarations in {nMods} modules use only the standard axioms."
    return 0
  IO.eprintln s!"audit: {offenders.size} declarations use forbidden axioms:"
  for (mod, decl, bad) in offenders do
    IO.eprintln s!"  {mod}: {decl} uses {bad.toList}"
  return 1
