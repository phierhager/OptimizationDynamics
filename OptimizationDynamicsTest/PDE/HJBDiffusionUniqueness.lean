/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.Viscosity.HJBDiffusionUniqueness

/-!
Smoke test for `HJBDiffusionUniqueness.lean`:
**Degenerate `d`-D controlled-diffusion HJB PDE** (stochastic volatility / Merton-type control):
- Control set `A = Set.Icc (0 : ℝ) 1` (genuinely **degenerate** at `a = 0` AND nonlinear in `D²u`!).
- Diffusion `σ(t, x, a) = a.val • (1 : Matrix (Fin d) (Fin d) ℝ)`.
- Zero drift, bounded running cost `ℓ(t, x, a) = a.val`.
- Verifies **unconditional uniqueness** `∀ t ∈ Ico 0 T, ∀ x ∈ K, u t x = v t x` with
  **zero `hCI`, zero `C^{1,1}`, zero semiconvexity, zero strict properness `γ > 0`**!
-/

open OptimizationDynamics.PDE.Viscosity Set

example {d : ℕ} {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M)
    {K Γ : Set (Fin d → ℝ)} (hK : IsCompact K) (hopen : IsOpen (K \ Γ))
    {u v : ℝ → (Fin d → ℝ) → ℝ}
    (hu_bd : ∀ t ∈ Icc 0 T, ∀ x ∈ K, |u t x| ≤ M)
    (hv_bd : ∀ t ∈ Icc 0 T, ∀ x ∈ K, |v t x| ≤ M)
    (hu_cont : Continuous fun z : ℝ × (Fin d → ℝ) ↦ u z.1 z.2)
    (hv_cont : Continuous fun z : ℝ × (Fin d → ℝ) ↦ v z.1 z.2)
    (hinit : ∀ x ∈ K, u 0 x = v 0 x)
    (hbdy : ∀ t ∈ Ico 0 T, ∀ x ∈ Γ, u t x = v t x)
    (hu_sol : IsParaVisc2Solution
      (hjbDiffOp (A := Icc (0 : ℝ) 1)
        (fun _ _ a ↦ a.1 • (1 : Matrix (Fin d) (Fin d) ℝ))
        (fun _ _ _ ↦ 0)
        (fun _ _ a ↦ a.1)) T (K \ Γ) u)
    (hv_sol : IsParaVisc2Solution
      (hjbDiffOp (A := Icc (0 : ℝ) 1)
        (fun _ _ a ↦ a.1 • (1 : Matrix (Fin d) (Fin d) ℝ))
        (fun _ _ _ ↦ 0)
        (fun _ _ a ↦ a.1)) T (K \ Γ) v) :
    ∀ t ∈ Ico 0 T, ∀ x ∈ K, u t x = v t x := by
  have : Nonempty (Icc (0 : ℝ) 1) := ⟨⟨0, left_mem_Icc.mpr zero_le_one⟩⟩
  have hD : DiffusionData
      (A := Icc (0 : ℝ) 1)
      (fun _ _ a ↦ a.1 • (1 : Matrix (Fin d) (Fin d) ℝ))
      (fun _ _ _ ↦ 0)
      (fun _ _ a ↦ a.1) :=
    { Mσ := Real.sqrt d
      Mb := 0
      Mℓ := 1
      Lσ := 0
      Lb := 0
      Lℓ := 0
      hMσ := Real.sqrt_nonneg _
      hMb := le_rfl
      hMℓ := zero_le_one
      hLσ := le_rfl
      hLb := le_rfl
      hLℓ := le_rfl
      σ_bd := fun _ _ a ↦ by
        rw [Real.sq_sqrt (Nat.cast_nonneg d)]
        unfold frobSq
        have ha : a.1 ^ 2 ≤ 1 := by nlinarith [a.2.1, a.2.2]
        calc ∑ i : Fin d, ∑ j : Fin d, ((a.1 • (1 : Matrix (Fin d) (Fin d) ℝ)) i j) ^ 2
            = ∑ i : Fin d, a.1 ^ 2 := Finset.sum_congr rfl fun i _ ↦ by
              simp [Matrix.one_apply]
          _ = (d : ℝ) * a.1 ^ 2 := by simp
          _ ≤ (d : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) d]
      b_bd := fun _ _ _ ↦ by simp [euclNorm, euclSq]
      ℓ_bd := fun _ _ a ↦ by rw [abs_of_nonneg a.2.1]; exact a.2.2
      σ_lip := fun _ _ _ _ _ ↦ by simp [frobSq]
      b_lip := fun _ _ _ _ _ ↦ by simp [euclNorm, euclSq]
      ℓ_lip := fun _ _ _ _ _ ↦ by simp }
  exact hjb_diffusion_uniqueness_uncond hD hT hM hK hopen hu_bd hv_bd hu_cont hv_cont
    hinit hbdy hu_sol hv_sol
