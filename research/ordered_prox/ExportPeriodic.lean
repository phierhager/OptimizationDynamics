/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Dynamics.OnlineLearning.PeriodicScalar
import Lean.Data.Json

/-! Export exact executed Lean traces for independent public-clock verification. -/

open Lean
open OptimizationDynamics.ScalarPerturbation.Periodic

def main : IO Unit := do
  let horizons := (List.range 16).map (· + 1) ++ [24, 32, 64, 128]
  let mut records : Array Json := #[]
  for horizon in horizons do
    for cell in List.range (2 * horizon) do
      let k : ℤ := (cell : ℤ) - horizon + 1
      for first in [true, false] do
        for mode in [0, 1] do
          let e := execute (observeCell k) horizon 0 (.initial first mode)
          records := records.push <| Json.mkObj [
            ("horizon", toJson horizon), ("cell", toJson k), ("first", toJson first),
            ("mode", toJson mode), ("losses", toJson e.deltas),
            ("final_score", toJson e.finalScore), ("mistakes", toJson e.mistakes)]
  let result := Json.mkObj [
    ("protocol", toJson "lean-periodic-controller-traces-v1"),
    ("date", toJson "2026-12-16"), ("base_research_commit", toJson "dacf74d"),
    ("generator", toJson "Periodic.execute; relative phase and two-step setup"),
    ("scope", toJson "exact execution evidence; not runtime, memory or energy measurements"),
    ("horizons", toJson horizons), ("cases", toJson records)]
  IO.println result.compress
