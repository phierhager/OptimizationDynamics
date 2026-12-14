/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import OptimizationDynamics.Dynamics.TransportDamping.Floor
public import OptimizationDynamics.PDE.Viscosity.Strip
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.ReduceModChar
import OptimizationDynamics.Dynamics.TransportDamping.Stationary
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.PDE.TransportDamping.Comparison

/-!
# Clipped stationary barriers for transport–damping

Comparison with clipped stationary shifts yields a uniform error estimate
with an arbitrary nonnegative scalar decay envelope.
-/

public section

namespace OptimizationDynamics.TransportDamping

open Set Filter Topology

open PDE.Viscosity

section

variable {ℓ T a b : ℝ} {A B μ : ℝ → ℝ}

/-- **The subsolution test at one point.**  If `W − φ` has a box maximum at a tested point
`(t,c)` where `W ≥ μ` and `W` is differentiable with `W_t + H_ℓ(c, W, W_c) ≤ 0`, then
`φ_t + H_ℓ(c, W, φ_c) ≤ 0`. -/
private theorem floor_subsolution_test {W φ : ℝ → ℝ → ℝ} {t c wt wc d e : ℝ} (hℓ : 0 < ℓ)
    (hB : 0 < B c) (ht : t ∈ Ioc (0 : ℝ) T) (hc : c ∈ Ico a b)
    (hWt : HasDerivAt (fun s ↦ W s c) wt t) (hWc : HasDerivAt (fun y ↦ W t y) wc c)
    (hφt : HasDerivAt (fun s ↦ φ s c) d t) (hφc : HasDerivAt (fun y ↦ φ t y) e c)
    (hmax : IsMaxOn (fun q : ℝ × ℝ ↦ W q.1 q.2 - φ q.1 q.2) (strip T a b) (t, c))
    (hμ : μ c ≤ W t c) (hcl : wt + floorHamiltonian ℓ A B μ c (W t c) wc ≤ 0) :
    d + floorHamiltonian ℓ A B μ c (W t c) e ≤ 0 := by
  have h1 := time_le_of_isMaxOn_strip ht ⟨hc.1, hc.2.le⟩ hWt hφt hmax
  have h2 := space_le_of_isMaxOn_strip ⟨ht.1.le, ht.2⟩ hc hWc hφc hmax
  have h3 := floorHamiltonian_antitone_slope (A := A) hℓ hB hμ h2
  linarith

/-- **The supersolution test at one point**, the mirror of `floor_subsolution_test`. -/
private theorem floor_supersolution_test {V φ : ℝ → ℝ → ℝ} {t c vt vc d e : ℝ} (hℓ : 0 < ℓ)
    (hB : 0 < B c) (ht : t ∈ Ioc (0 : ℝ) T) (hc : c ∈ Ico a b)
    (hVt : HasDerivAt (fun s ↦ V s c) vt t) (hVc : HasDerivAt (fun y ↦ V t y) vc c)
    (hφt : HasDerivAt (fun s ↦ φ s c) d t) (hφc : HasDerivAt (fun y ↦ φ t y) e c)
    (hmin : IsMinOn (fun q : ℝ × ℝ ↦ V q.1 q.2 - φ q.1 q.2) (strip T a b) (t, c))
    (hμ : μ c ≤ V t c) (hcl : 0 ≤ vt + floorHamiltonian ℓ A B μ c (V t c) vc) :
    0 ≤ d + floorHamiltonian ℓ A B μ c (V t c) e := by
  have h1 := le_time_of_isMinOn_strip ht ⟨hc.1, hc.2.le⟩ hVt hφt hmin
  have h2 := le_space_of_isMinOn_strip ⟨ht.1.le, ht.2⟩ hc hVc hφc hmin
  have h3 := floorHamiltonian_antitone_slope (A := A) hℓ hB hμ h2
  linarith

end

private theorem anchor_isSubsolution {ℓ T a b : ℝ} {A B μ : ℝ → ℝ}
    (hA : ∀ c ∈ Ico a b, 0 ≤ A c) :
    IsStripSubsolution (floorHamiltonian ℓ A B μ) T a b (fun _ c ↦ μ c) := by
  intro φ φt φc t c ht hc hφt _ _ _ hmax
  have ht' := time_le_of_isMaxOn_strip ht ⟨hc.1, hc.2.le⟩
    (hasDerivAt_const t (μ c)) (hφt t c) hmax
  change φt t c + floorHamiltonian ℓ A B μ c (μ c) (φc t c) ≤ 0
  simpa [floorHamiltonian] using sub_nonpos_of_le (ht'.trans (hA c hc))

private noncomputable def upperBarrier (V s e : ℝ → ℝ) (t c : ℝ) : ℝ :=
  min (V c) (s c + e t)

private noncomputable def lowerBarrier (μ s e : ℝ → ℝ) (t c : ℝ) : ℝ :=
  max (μ c) (s c - e t)

/-- **Sup-norm error bound from clipped stationary barriers.** A scalar envelope dominates the
deviation from a stationary profile if it bounds the initial error and its decay is dominated
by the local damping where a shifted branch is active. The proof uses viscosity comparison.
The bound differs from [bichler2026], Appendix B, in treating a slope-clamped equation on
an arbitrary interval with a prescribed stationary upper barrier. -/
@[cite bichler2026 "Appendix B, scalar envelopes for Theorem 1(ii)" (relation := adapted)]
theorem uniform_error_le_of_decay_envelope
    {A B μ V s Ds e ed : ℝ → ℝ} {ℓ T a b : ℝ}
    (hAc : ContinuousOn A (Icc a b)) (hBc : Continuous B) (hμc : Continuous μ)
    (hVc : Continuous V) (hsc : Continuous s)
    (hB : ∀ c ∈ Ico a b, 0 < B c) (hℓ : 0 < ℓ)
    (hA : ∀ c ∈ Ico a b, 0 ≤ A c)
    (hs : ∀ c ∈ Ico a b, HasDerivAt s (Ds c) c)
    (heq : ∀ c ∈ Ico a b, A c * Ds c = B c * (s c - μ c))
    (hfl : ∀ c ∈ Ico a b, ℓ * B c ≤ Ds c)
    (hV : IsStripSupersolution (floorHamiltonian ℓ A B μ) T a b (fun _ c ↦ V c))
    (hV1 : V b = μ b) (hs1 : s b = μ b)
    (hec : ContinuousOn e (Icc 0 T))
    (hed : ∀ t ∈ Ioc (0 : ℝ) T, HasDerivAt e (ed t) t)
    (he0 : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ e t)
    (hdamp : ∀ t ∈ Ioc (0 : ℝ) T, ∀ c ∈ Ico a b,
      e t ≤ max (V c - s c) (s c - μ c) → -(ed t) * Ds c ≤ B c * e t)
    {β : ℝ → ℝ → ℝ}
    (hβc : ContinuousOn (fun q : ℝ × ℝ ↦ β q.1 q.2) (strip T a b))
    (hsol : IsStripSolution (floorHamiltonian ℓ A B μ) T a b β)
    (hβ1 : ∀ t ∈ Icc (0 : ℝ) T, β t b = μ b)
    (hβ0 : ∀ c ∈ Icc a b, μ c ≤ β 0 c ∧ β 0 c ≤ V c)
    (herr0 : ∀ c ∈ Icc a b, |β 0 c - s c| ≤ e 0) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ c ∈ Icc a b,
      |β t c - s c| ≤ e t := by
  have hanchor : ∀ c ∈ Ico a b, μ c ≤ s c := fun c hc ↦
    anchor_le_stationary (hB c hc) (hA c hc)
      ((mul_pos hℓ (hB c hc)).le.trans (hfl c hc)) (heq c hc)
  have hU : IsStripSupersolution (floorHamiltonian ℓ A B μ) T a b
      (upperBarrier V s e) := by
    intro φ φt φc t c ht hc hφt hφc hφtc hφcc hmin
    by_cases h : V c ≤ s c + e t
    · change 0 ≤ φt t c + floorHamiltonian ℓ A B μ c
        (min (V c) (s c + e t)) (φc t c)
      rw [min_eq_left h]
      apply hV φ φt φc t c ht hc hφt hφc hφtc hφcc
      intro q hq
      have h1 := hmin hq
      dsimp [upperBarrier] at h1
      rw [min_eq_left h] at h1
      have h2 := min_le_left (V q.2) (s q.2 + e q.1)
      dsimp
      linarith
    · have hD := (mul_pos hℓ (hB c hc)).trans_le (hfl c hc)
      have hd := hdamp t ht c hc (le_max_of_le_left (by linarith))
      have hH : floorHamiltonian ℓ A B μ c (s c + e t) (Ds c) =
          B c * e t / Ds c := by
        rw [floorHamiltonian_of_floor_le (hfl c hc)]
        field_simp
        nlinarith [heq c hc]
      have hcl : 0 ≤ ed t + floorHamiltonian ℓ A B μ c (s c + e t) (Ds c) := by
        rw [hH]
        have hd' := (le_div_iff₀ hD).mpr hd
        linarith
      change 0 ≤ φt t c + floorHamiltonian ℓ A B μ c
        (min (V c) (s c + e t)) (φc t c)
      rw [min_eq_right (lt_of_not_ge h).le]
      apply floor_supersolution_test hℓ (hB c hc) ht hc
        ((hed t ht).const_add (s c)) ((hs c hc).add_const (e t))
        (hφt t c) (hφc t c) _ (by linarith [hanchor c hc, he0 t ⟨ht.1.le, ht.2⟩]) hcl
      intro q hq
      have h1 := hmin hq
      dsimp [upperBarrier] at h1
      rw [min_eq_right (lt_of_not_ge h).le] at h1
      have h2 := min_le_right (V q.2) (s q.2 + e q.1)
      dsimp
      linarith
  have hL : IsStripSubsolution (floorHamiltonian ℓ A B μ) T a b
      (lowerBarrier μ s e) := by
    intro φ φt φc t c ht hc hφt hφc hφtc hφcc hmax
    by_cases h : s c - e t ≤ μ c
    · change φt t c + floorHamiltonian ℓ A B μ c
        (max (μ c) (s c - e t)) (φc t c) ≤ 0
      rw [max_eq_left h]
      apply anchor_isSubsolution hA φ φt φc t c ht hc hφt hφc hφtc hφcc
      intro q hq
      have h1 := hmax hq
      dsimp [lowerBarrier] at h1
      rw [max_eq_left h] at h1
      have h2 := le_max_left (μ q.2) (s q.2 - e q.1)
      dsimp
      linarith
    · have hD := (mul_pos hℓ (hB c hc)).trans_le (hfl c hc)
      have hd := hdamp t ht c hc (le_max_of_le_right (by linarith))
      have hH : floorHamiltonian ℓ A B μ c (s c - e t) (Ds c) =
          -(B c * e t / Ds c) := by
        rw [floorHamiltonian_of_floor_le (hfl c hc)]
        field_simp
        nlinarith [heq c hc]
      have hcl : -ed t + floorHamiltonian ℓ A B μ c (s c - e t) (Ds c) ≤ 0 := by
        rw [hH]
        have hd' := (le_div_iff₀ hD).mpr hd
        linarith
      change φt t c + floorHamiltonian ℓ A B μ c
        (max (μ c) (s c - e t)) (φc t c) ≤ 0
      rw [max_eq_right (lt_of_not_ge h).le]
      apply floor_subsolution_test hℓ (hB c hc) ht hc
        ((hed t ht).const_sub (s c)) ((hs c hc).sub_const (e t))
        (hφt t c) (hφc t c) _ (lt_of_not_ge h).le hcl
      intro q hq
      have h1 := hmax hq
      dsimp [lowerBarrier] at h1
      rw [max_eq_right (lt_of_not_ge h).le] at h1
      have h2 := le_max_right (μ q.2) (s q.2 - e q.1)
      dsimp
      linarith
  have hebox : ContinuousOn (fun q : ℝ × ℝ ↦ e q.1) (strip T a b) :=
    hec.comp continuousOn_fst (fun _ hq ↦ hq.1)
  have hUc : ContinuousOn (fun q : ℝ × ℝ ↦ upperBarrier V s e q.1 q.2)
      (strip T a b) := by
    unfold upperBarrier
    intro q hq
    exact ((hVc.comp continuous_snd).continuousAt.continuousWithinAt).min
      (((hsc.comp continuous_snd).continuousAt.continuousWithinAt).add (hebox q hq))
  have hLc : ContinuousOn (fun q : ℝ × ℝ ↦ lowerBarrier μ s e q.1 q.2)
      (strip T a b) := by
    unfold lowerBarrier
    intro q hq
    exact ((hμc.comp continuous_snd).continuousAt.continuousWithinAt).max
      (((hsc.comp continuous_snd).continuousAt.continuousWithinAt).sub (hebox q hq))
  have hu := floor_comparison (a := a) (b := b) hAc hBc.continuousOn hμc.continuousOn hB hℓ
    hβc hUc hsol.1 hU
    (fun c hc ↦ le_min (hβ0 c hc).2 (by linarith [(abs_le.mp (herr0 c hc)).2]))
    (fun t ht ↦ by
      dsimp [upperBarrier]
      rw [hV1, hs1, hβ1 t ht]
      exact le_min le_rfl (by linarith [he0 t ht]))
  have hl := floor_comparison (a := a) (b := b) hAc hBc.continuousOn hμc.continuousOn hB hℓ
    hLc hβc hL hsol.2
    (fun c hc ↦ max_le (hβ0 c hc).1 (by linarith [(abs_le.mp (herr0 c hc)).1]))
    (fun t ht ↦ by
      dsimp [lowerBarrier]
      rw [hs1, hβ1 t ht]
      exact max_le le_rfl (by linarith [he0 t ht]))
  intro t ht c hc
  have hup := (hu t ht c hc).trans (min_le_right _ _)
  have hlo := (le_max_right _ _).trans (hl t ht c hc)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end OptimizationDynamics.TransportDamping
