/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Viscosity.Strip
public import OptimizationDynamics.Dynamics.TransportDamping.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.ENatToNat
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
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import OptimizationDynamics.PDE.Viscosity.Comparison

/-!
# The singular transport–damping equation

The slope denominator is evaluated only at positive test slopes.
At subsolution contact below the anchor the time inequality remains,
while supersolutions are tested by lower contacts with positive slope.
-/

@[expose] public section

namespace OptimizationDynamics.TransportDamping

open Set Filter Topology

open PDE.Viscosity

/-- Singular viscosity subsolution of the transport–damping equation on a strip. -/
def IsSingularSub (A B μ : ℝ → ℝ) (T a b : ℝ) (v : ℝ → ℝ → ℝ) : Prop :=
  ∀ φ φt φc : ℝ → ℝ → ℝ, ∀ t c : ℝ, t ∈ Ioc (0 : ℝ) T → c ∈ Ico a b →
    (∀ s x : ℝ, HasDerivAt (fun σ ↦ φ σ x) (φt s x) s) →
    (∀ s x : ℝ, HasDerivAt (fun y ↦ φ s y) (φc s x) x) →
    Continuous (fun q : ℝ × ℝ ↦ φt q.1 q.2) →
    Continuous (fun q : ℝ × ℝ ↦ φc q.1 q.2) →
    IsMaxOn (fun q : ℝ × ℝ ↦ v q.1 q.2 - φ q.1 q.2) (strip T a b) (t, c) →
    (μ c < v t c → 0 < φc t c ∧ φt t c + singularH A B μ c (v t c) (φc t c) ≤ 0) ∧
    (v t c ≤ μ c → φt t c ≤ A c)

/-- **Singular viscosity supersolution** of `(GF)` with coefficients `(A, B, μ)`. -/
def IsSingularSuper (A B μ : ℝ → ℝ) (T a b : ℝ) (v : ℝ → ℝ → ℝ) : Prop :=
  ∀ φ φt φc : ℝ → ℝ → ℝ, ∀ t c : ℝ, t ∈ Ioc (0 : ℝ) T → c ∈ Ico a b →
    (∀ s x : ℝ, HasDerivAt (fun σ ↦ φ σ x) (φt s x) s) →
    (∀ s x : ℝ, HasDerivAt (fun y ↦ φ s y) (φc s x) x) →
    Continuous (fun q : ℝ × ℝ ↦ φt q.1 q.2) →
    Continuous (fun q : ℝ × ℝ ↦ φc q.1 q.2) →
    IsMinOn (fun q : ℝ × ℝ ↦ v q.1 q.2 - φ q.1 q.2) (strip T a b) (t, c) →
    0 < φc t c → 0 ≤ φt t c + singularH A B μ c (v t c) (φc t c)

/-- **Singular viscosity solution**: both. -/
def IsSingularSolution (A B μ : ℝ → ℝ) (T a b : ℝ) (v : ℝ → ℝ → ℝ) : Prop :=
  IsSingularSub A B μ T a b v ∧ IsSingularSuper A B μ T a b v

section Classical

variable {A B μ : ℝ → ℝ} {T a b : ℝ} {U Ut Uc : ℝ → ℝ → ℝ}

/-- **A classical subsolution with positive slope is a singular subsolution.**  At a contact
from above, `φ_t ≤ U_t` (from the past) and `φ_c ≥ U_c > 0` (from the right); above the anchor
the Hamiltonian is antitone in the slope, and on the anchor `U_t ≤ A`. -/
theorem isSingularSub_of_classical (hB : ∀ c ∈ Ico a b, 0 ≤ B c)
    (hUt : ∀ t ∈ Ioc (0 : ℝ) T, ∀ c ∈ Ico a b, HasDerivAt (fun s ↦ U s c) (Ut t c) t)
    (hUc : ∀ t ∈ Ioc (0 : ℝ) T, ∀ c ∈ Ico a b, HasDerivAt (fun y ↦ U t y) (Uc t c) c)
    (hμU : ∀ t ∈ Ioc (0 : ℝ) T, ∀ c ∈ Ico a b, μ c ≤ U t c)
    (hUc_pos : ∀ t ∈ Ioc (0 : ℝ) T, ∀ c ∈ Ico a b, 0 < Uc t c)
    (hpde : ∀ t ∈ Ioc (0 : ℝ) T, ∀ c ∈ Ico a b,
      Ut t c + singularH A B μ c (U t c) (Uc t c) ≤ 0) :
    IsSingularSub A B μ T a b U := by
  intro φ φt φc t c ht hc hφt hφc _ _ hmax
  have htime : φt t c ≤ Ut t c :=
    time_le_of_isMaxOn_strip (u := U) (φ := φ) ht ⟨hc.1, hc.2.le⟩ (hUt t ht c hc) (hφt t c) hmax
  have hcost : Uc t c ≤ φc t c :=
    space_le_of_isMaxOn_strip (u := U) (φ := φ) ⟨ht.1.le, ht.2⟩ hc (hUc t ht c hc) (hφc t c) hmax
  have hpos := hUc_pos t ht c hc
  have hpde' := hpde t ht c hc
  have hnum : 0 ≤ B c * (U t c - μ c) := mul_nonneg (hB c hc) (by linarith [hμU t ht c hc])
  refine ⟨fun _ ↦ ⟨hpos.trans_le hcost, ?_⟩, fun hle ↦ ?_⟩
  · have h := div_le_div_of_nonneg_left hnum hpos hcost
    unfold singularH at hpde' ⊢
    linarith
  · have hUμ : U t c = μ c := le_antisymm hle (hμU t ht c hc)
    unfold singularH at hpde'
    rw [hUμ, sub_self, mul_zero, zero_div] at hpde'
    linarith

/-- **A classical supersolution with positive slope is a singular supersolution.**  At a
contact from below with positive test slope, `φ_t ≥ U_t` and `0 < φ_c ≤ U_c`; above the anchor
the Hamiltonian is antitone in the slope. -/
theorem isSingularSuper_of_classical (hB : ∀ c ∈ Ico a b, 0 ≤ B c)
    (hUt : ∀ t ∈ Ioc (0 : ℝ) T, ∀ c ∈ Ico a b, HasDerivAt (fun s ↦ U s c) (Ut t c) t)
    (hUc : ∀ t ∈ Ioc (0 : ℝ) T, ∀ c ∈ Ico a b, HasDerivAt (fun y ↦ U t y) (Uc t c) c)
    (hμU : ∀ t ∈ Ioc (0 : ℝ) T, ∀ c ∈ Ico a b, μ c ≤ U t c)
    (hpde : ∀ t ∈ Ioc (0 : ℝ) T, ∀ c ∈ Ico a b,
      0 ≤ Ut t c + singularH A B μ c (U t c) (Uc t c)) :
    IsSingularSuper A B μ T a b U := by
  intro φ φt φc t c ht hc hφt hφc _ _ hmin hφpos
  have htime : Ut t c ≤ φt t c :=
    le_time_of_isMinOn_strip (u := U) (φ := φ) ht ⟨hc.1, hc.2.le⟩ (hUt t ht c hc) (hφt t c) hmin
  have hcost : φc t c ≤ Uc t c :=
    le_space_of_isMinOn_strip (u := U) (φ := φ) ⟨ht.1.le, ht.2⟩ hc (hUc t ht c hc) (hφc t c) hmin
  have hnum : 0 ≤ B c * (U t c - μ c) := mul_nonneg (hB c hc) (by linarith [hμU t ht c hc])
  have h := div_le_div_of_nonneg_left hnum hφpos hcost
  have hpde' := hpde t ht c hc
  unfold singularH at hpde' ⊢
  linarith

/-- **A classical solution with positive slope is a singular solution.** -/
theorem isSingularSolution_of_classical (hB : ∀ c ∈ Ico a b, 0 ≤ B c)
    (hUt : ∀ t ∈ Ioc (0 : ℝ) T, ∀ c ∈ Ico a b, HasDerivAt (fun s ↦ U s c) (Ut t c) t)
    (hUc : ∀ t ∈ Ioc (0 : ℝ) T, ∀ c ∈ Ico a b, HasDerivAt (fun y ↦ U t y) (Uc t c) c)
    (hμU : ∀ t ∈ Ioc (0 : ℝ) T, ∀ c ∈ Ico a b, μ c ≤ U t c)
    (hUc_pos : ∀ t ∈ Ioc (0 : ℝ) T, ∀ c ∈ Ico a b, 0 < Uc t c)
    (hpde : ∀ t ∈ Ioc (0 : ℝ) T, ∀ c ∈ Ico a b,
      Ut t c + singularH A B μ c (U t c) (Uc t c) = 0) :
    IsSingularSolution A B μ T a b U :=
  ⟨isSingularSub_of_classical hB hUt hUc hμU hUc_pos fun t ht c hc ↦ (hpde t ht c hc).le,
    isSingularSuper_of_classical hB hUt hUc hμU fun t ht c hc ↦ (hpde t ht c hc).ge⟩

end Classical

/-! ### The comparison principle -/

set_option maxHeartbeats 2000000 in
-- Doubling time and space and passing to a compact subsequence require extra heartbeats.
/-- **Comparison for the singular equation.**  Let `A, B, μ` be continuous on `[a,b]` with
`B > 0` on `[a,b)` (no monotonicity of `μ` and no sign of `A` is used).  If `u` is a continuous
singular subsolution and `v` a continuous singular supersolution with `v ≥ μ` on the box, and
`u ≤ v` at `t = 0` and at `c = b`, then `u ≤ v` on the whole strip `[0,T] × [a,b]`. -/
theorem singular_comparison {A B μ : ℝ → ℝ} {T a b : ℝ} {u v : ℝ → ℝ → ℝ}
    (hA : ContinuousOn A (Icc a b)) (hB : ContinuousOn B (Icc a b))
    (hμ : ContinuousOn μ (Icc a b)) (hBpos : ∀ c ∈ Ico a b, 0 < B c)
    (hu : ContinuousOn (fun q : ℝ × ℝ ↦ u q.1 q.2) (strip T a b))
    (hv : ContinuousOn (fun q : ℝ × ℝ ↦ v q.1 q.2) (strip T a b))
    (hvμ : ∀ t ∈ Icc (0 : ℝ) T, ∀ c ∈ Icc a b, μ c ≤ v t c)
    (hsub : IsSingularSub A B μ T a b u) (hsuper : IsSingularSuper A B μ T a b v)
    (hinit : ∀ c ∈ Icc a b, u 0 c ≤ v 0 c)
    (hright : ∀ t ∈ Icc (0 : ℝ) T, u t b ≤ v t b) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ c ∈ Icc a b, u t c ≤ v t c := by
  by_contra hcon
  simp only [not_forall, not_le] at hcon
  obtain ⟨t₀, ht₀, c₀, hc₀, hlt⟩ := hcon
  set Q : Set (ℝ × ℝ) := strip T a b with hQdef
  have hQc : IsCompact Q := isCompact_strip T a b
  have hp₀Q : ((t₀, c₀) : ℝ × ℝ) ∈ Q := ⟨ht₀, hc₀⟩
  have hT : 0 ≤ T := ht₀.1.trans ht₀.2
  -- the tilt `η`, small enough that the tilted gap stays positive at `(t₀, c₀)`
  set η : ℝ := (u t₀ c₀ - v t₀ c₀) / (2 * (T + 1)) with hηdef
  have hη : 0 < η := div_pos (by linarith) (by linarith)
  have hηt₀ : η * t₀ < u t₀ c₀ - v t₀ c₀ := by
    have h1 : η * t₀ ≤ η * T := mul_le_mul_of_nonneg_left ht₀.2 hη.le
    have h2 : η * T < u t₀ c₀ - v t₀ c₀ := by
      rw [hηdef, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  clear_value η
  -- the maximal tilted gap `M > 0`
  have hgc : ContinuousOn (fun q : ℝ × ℝ ↦ u q.1 q.2 - η * q.1 - v q.1 q.2) Q :=
    (hu.sub (continuousOn_const.mul continuousOn_fst)).sub hv
  obtain ⟨P, hPQ, hPmax⟩ := hQc.exists_isMaxOn ⟨_, hp₀Q⟩ hgc
  set M : ℝ := u P.1 P.2 - η * P.1 - v P.1 P.2 with hMdef
  have hM : 0 < M := by
    have h : u t₀ c₀ - η * t₀ - v t₀ c₀ ≤ M := hPmax hp₀Q
    linarith
  -- bounds
  obtain ⟨Cu, hCu⟩ := hQc.exists_bound_of_continuousOn hu
  obtain ⟨Cv, hCv⟩ := hQc.exists_bound_of_continuousOn hv
  -- the doubled functionals and their maximisers
  set ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1) with hεdef
  have hεpos : ∀ n, 0 < ε n := fun n ↦ by rw [hεdef]; positivity
  have hεtend : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set Φ : ℕ → (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun n w ↦
    u w.1.1 w.1.2 - η * w.1.1 - v w.2.1 w.2.2
      - ((w.1.1 - w.2.1) ^ 2 + (w.1.2 - w.2.2) ^ 2) / (2 * ε n) with hΦdef
  have hΦc : ∀ n, ContinuousOn (Φ n) (Q ×ˢ Q) := by
    intro n
    have h1 : ContinuousOn (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦ u w.1.1 w.1.2) (Q ×ˢ Q) :=
      hu.comp continuousOn_fst fun w hw ↦ hw.1
    have h2 : ContinuousOn (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦ v w.2.1 w.2.2) (Q ×ˢ Q) :=
      hv.comp continuousOn_snd fun w hw ↦ hw.2
    exact ((h1.sub (by fun_prop)).sub h2).sub (by fun_prop)
  have hprodc : IsCompact (Q ×ˢ Q) := hQc.prod hQc
  have hmaxex : ∀ n : ℕ, ∃ w ∈ Q ×ˢ Q, IsMaxOn (Φ n) (Q ×ˢ Q) w :=
    fun n ↦ hprodc.exists_isMaxOn ⟨((t₀, c₀), (t₀, c₀)), ⟨hp₀Q, hp₀Q⟩⟩ (hΦc n)
  choose W hWQ hWmax using hmaxex
  have hWmax' : ∀ n, ∀ z ∈ Q ×ˢ Q, Φ n z ≤ Φ n (W n) := fun n z hz ↦ hWmax n hz
  -- the maximum is at least `M`
  have hΦM : ∀ n, M ≤ Φ n (W n) := by
    intro n
    have h := hWmax' n (P, P) ⟨hPQ, hPQ⟩
    have e : Φ n (P, P) = M := by simp [hΦdef, hMdef]
    linarith
  have hpenpos : ∀ n, 0 ≤ (((W n).1.1 - (W n).2.1) ^ 2 + ((W n).1.2 - (W n).2.2) ^ 2)
      / (2 * ε n) := fun n ↦ by have := hεpos n; positivity
  have hgapn : ∀ n, M ≤ u (W n).1.1 (W n).1.2 - η * (W n).1.1 - v (W n).2.1 (W n).2.2 := by
    intro n
    have h := hΦM n
    have hp := hpenpos n
    simp only [hΦdef] at h
    linarith
  -- the penalisation estimate
  have hpen : ∀ n, ((W n).1.1 - (W n).2.1) ^ 2 + ((W n).1.2 - (W n).2.2) ^ 2
      ≤ (Cu + Cv) * (2 * ε n) := by
    intro n
    have h := hΦM n
    simp only [hΦdef] at h
    have h1 := hCu (W n).1 (hWQ n).1
    have h2 := hCv (W n).2 (hWQ n).2
    rw [Real.norm_eq_abs] at h1 h2
    have hη1 : 0 ≤ η * (W n).1.1 := mul_nonneg hη.le (hWQ n).1.1.1
    have hdiv : (((W n).1.1 - (W n).2.1) ^ 2 + ((W n).1.2 - (W n).2.2) ^ 2) / (2 * ε n)
        ≤ Cu + Cv := by
      linarith [(abs_le.mp h1).2, (abs_le.mp h2).1]
    rwa [div_le_iff₀ (by linarith [hεpos n])] at hdiv
  have hdtend : Tendsto
      (fun n ↦ ((W n).1.1 - (W n).2.1) ^ 2 + ((W n).1.2 - (W n).2.2) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ by positivity) hpen ?_
    have := (hεtend.const_mul 2).const_mul (Cu + Cv)
    simpa using this
  -- a convergent subsequence of maximisers
  obtain ⟨Wl, hWlQ, φs, hφs, hφtend⟩ := hprodc.tendsto_subseq hWQ
  have hA1 : Tendsto (fun n ↦ (W (φs n)).1) atTop (𝓝 Wl.1) :=
    (continuous_fst.tendsto _).comp hφtend
  have hA2 : Tendsto (fun n ↦ (W (φs n)).2) atTop (𝓝 Wl.2) :=
    (continuous_snd.tendsto _).comp hφtend
  have hd0 : Tendsto (fun n ↦ ((W (φs n)).1.1 - (W (φs n)).2.1) ^ 2
      + ((W (φs n)).1.2 - (W (φs n)).2.2) ^ 2) atTop (𝓝 0) :=
    hdtend.comp hφs.tendsto_atTop
  have hcomp : ∀ (g : ℝ × ℝ → ℝ), Continuous g →
      Tendsto (fun n ↦ (g (W (φs n)).1 - g (W (φs n)).2) ^ 2) atTop (𝓝 0) →
      g Wl.1 = g Wl.2 := by
    intro g hg hsq
    have habs : Tendsto (fun n ↦ |g (W (φs n)).1 - g (W (φs n)).2|) atTop (𝓝 0) := by
      have h := hsq.sqrt
      simpa [Real.sqrt_sq_eq_abs] using h
    have hzero : Tendsto (fun n ↦ g (W (φs n)).1 - g (W (φs n)).2) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa using habs
    have hlim : Tendsto (fun n ↦ g (W (φs n)).1 - g (W (φs n)).2) atTop
        (𝓝 (g Wl.1 - g Wl.2)) := ((hg.tendsto _).comp hA1).sub ((hg.tendsto _).comp hA2)
    have := tendsto_nhds_unique hlim hzero
    linarith [sub_eq_zero.mp this]
  have hAeq : Wl.1 = Wl.2 := by
    have h1 : (Wl.1).1 = (Wl.2).1 := by
      refine hcomp (fun q ↦ q.1) continuous_fst ?_
      refine squeeze_zero (fun n ↦ sq_nonneg _) (fun n ↦ ?_) hd0
      nlinarith [sq_nonneg ((W (φs n)).1.2 - (W (φs n)).2.2)]
    have h2 : (Wl.1).2 = (Wl.2).2 := by
      refine hcomp (fun q ↦ q.2) continuous_snd ?_
      refine squeeze_zero (fun n ↦ sq_nonneg _) (fun n ↦ ?_) hd0
      nlinarith [sq_nonneg ((W (φs n)).1.1 - (W (φs n)).2.1)]
    exact Prod.ext h1 h2
  -- limits of continuous expressions along the subsequence
  have hseq : Tendsto (fun n ↦ W (φs n)) atTop (𝓝[Q ×ˢ Q] Wl) :=
    tendsto_nhdsWithin_iff.mpr ⟨hφtend, Eventually.of_forall fun n ↦ hWQ (φs n)⟩
  have hlimF : ∀ F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ, ContinuousOn F (Q ×ˢ Q) →
      Tendsto (fun n ↦ F (W (φs n))) atTop (𝓝 (F Wl)) :=
    fun F hF ↦ (hF Wl hWlQ).tendsto.comp hseq
  have hmaps1 : MapsTo (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦ w.1.2) (Q ×ˢ Q) (Icc a b) :=
    fun w hw ↦ hw.1.2
  have hmaps2 : MapsTo (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦ w.2.2) (Q ×ˢ Q) (Icc a b) :=
    fun w hw ↦ hw.2.2
  have hu1 : ContinuousOn (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦ u w.1.1 w.1.2) (Q ×ˢ Q) :=
    hu.comp continuousOn_fst fun w hw ↦ hw.1
  have hv2 : ContinuousOn (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦ v w.2.1 w.2.2) (Q ×ˢ Q) :=
    hv.comp continuousOn_snd fun w hw ↦ hw.2
  have hA1c : ContinuousOn (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦ A w.1.2) (Q ×ˢ Q) :=
    hA.comp (by fun_prop) hmaps1
  have hA2c : ContinuousOn (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦ A w.2.2) (Q ×ˢ Q) :=
    hA.comp (by fun_prop) hmaps2
  have hB1c : ContinuousOn (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦ B w.1.2) (Q ×ˢ Q) :=
    hB.comp (by fun_prop) hmaps1
  have hB2c : ContinuousOn (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦ B w.2.2) (Q ×ˢ Q) :=
    hB.comp (by fun_prop) hmaps2
  have hμ1c : ContinuousOn (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦ μ w.1.2) (Q ×ˢ Q) :=
    hμ.comp (by fun_prop) hmaps1
  have hμ2c : ContinuousOn (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦ μ w.2.2) (Q ×ˢ Q) :=
    hμ.comp (by fun_prop) hmaps2
  -- the limit point realises the maximal tilted gap
  have hpQ : Wl.1 ∈ Q := hWlQ.1
  have hlimgap : M ≤ u Wl.1.1 Wl.1.2 - η * Wl.1.1 - v Wl.1.1 Wl.1.2 := by
    have hηc : ContinuousOn (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦ η * w.1.1) (Q ×ˢ Q) := by fun_prop
    have hlim := hlimF _ ((hu1.sub hηc).sub hv2)
    have h := ge_of_tendsto hlim (Eventually.of_forall fun n ↦ hgapn (φs n))
    change M ≤ u Wl.1.1 Wl.1.2 - η * Wl.1.1 - v Wl.2.1 Wl.2.2 at h
    rwa [← hAeq] at h
  -- hence the limit point is interior in the parabolic sense
  have ht_pos : 0 < Wl.1.1 := by
    rcases eq_or_lt_of_le hpQ.1.1 with h | h
    · exfalso
      have hb : u Wl.1.1 Wl.1.2 ≤ v Wl.1.1 Wl.1.2 := by rw [← h]; exact hinit _ hpQ.2
      have h0 : η * Wl.1.1 = 0 := by rw [← h]; ring
      linarith
    · exact h
  have hc_lt : Wl.1.2 < b := by
    rcases eq_or_lt_of_le hpQ.2.2 with h | h
    · exfalso
      have hb : u Wl.1.1 Wl.1.2 ≤ v Wl.1.1 Wl.1.2 := by rw [h]; exact hright _ hpQ.1
      have h0 : 0 ≤ η * Wl.1.1 := mul_nonneg hη.le hpQ.1.1
      linarith
    · exact h
  have hBc_pos : 0 < B Wl.1.2 := hBpos _ ⟨hpQ.2.1, hc_lt⟩
  have hvμ_lim : μ Wl.1.2 ≤ v Wl.1.1 Wl.1.2 := hvμ _ hpQ.1 _ hpQ.2
  have hηt_lim : 0 ≤ η * Wl.1.1 := mul_nonneg hη.le hpQ.1.1
  -- the eventual properties of the maximisers
  have ev1 : ∀ᶠ n in atTop, 0 < (W (φs n)).1.1 :=
    (hlimF (fun w ↦ w.1.1) (by fun_prop)).eventually_const_lt ht_pos
  have ev2 : ∀ᶠ n in atTop, 0 < (W (φs n)).2.1 := by
    have h := hlimF (fun w ↦ w.2.1) (by fun_prop)
    rw [← hAeq] at h
    exact h.eventually_const_lt ht_pos
  have ev3 : ∀ᶠ n in atTop, (W (φs n)).1.2 < b :=
    (hlimF (fun w ↦ w.1.2) (by fun_prop)).eventually_lt_const hc_lt
  have ev4 : ∀ᶠ n in atTop, (W (φs n)).2.2 < b := by
    have h := hlimF (fun w ↦ w.2.2) (by fun_prop)
    rw [← hAeq] at h
    exact h.eventually_lt_const hc_lt
  have ev5 : ∀ᶠ n in atTop, μ (W (φs n)).1.2 < u (W (φs n)).1.1 (W (φs n)).1.2 := by
    have h := hlimF _ (hu1.sub hμ1c)
    have hpos : 0 < u Wl.1.1 Wl.1.2 - μ Wl.1.2 := by linarith
    filter_upwards [h.eventually_const_lt hpos] with n hn
    exact sub_pos.mp (show 0 < u (W (φs n)).1.1 (W (φs n)).1.2 - μ (W (φs n)).1.2 from hn)
  have ev6 : ∀ᶠ n in atTop, A (W (φs n)).1.2 - A (W (φs n)).2.2 < η := by
    have h := hlimF _ (hA1c.sub hA2c)
    change Tendsto (fun n ↦ A (W (φs n)).1.2 - A (W (φs n)).2.2) atTop
      (𝓝 (A Wl.1.2 - A Wl.2.2)) at h
    rw [← hAeq, sub_self] at h
    exact h.eventually_lt_const hη
  have ev7 : ∀ᶠ n in atTop, 0 < B (W (φs n)).1.2 * (u (W (φs n)).1.1 (W (φs n)).1.2
      - μ (W (φs n)).1.2) - B (W (φs n)).2.2 * (v (W (φs n)).2.1 (W (φs n)).2.2
      - μ (W (φs n)).2.2) := by
    have hc : ContinuousOn (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦ B w.1.2 * (u w.1.1 w.1.2 - μ w.1.2)
        - B w.2.2 * (v w.2.1 w.2.2 - μ w.2.2)) (Q ×ˢ Q) :=
      (hB1c.mul (hu1.sub hμ1c)).sub (hB2c.mul (hv2.sub hμ2c))
    have h := hlimF _ hc
    rw [← hAeq] at h
    have hpos : 0 < B Wl.1.2 * (u Wl.1.1 Wl.1.2 - μ Wl.1.2)
        - B Wl.1.2 * (v Wl.1.1 Wl.1.2 - μ Wl.1.2) := by
      have e : B Wl.1.2 * (u Wl.1.1 Wl.1.2 - μ Wl.1.2)
          - B Wl.1.2 * (v Wl.1.1 Wl.1.2 - μ Wl.1.2)
          = B Wl.1.2 * (u Wl.1.1 Wl.1.2 - v Wl.1.1 Wl.1.2) := by ring
      rw [e]
      exact mul_pos hBc_pos (by linarith)
    exact h.eventually_const_lt hpos
  obtain ⟨n, h1, h2, h3, h4, h5, h6, h7⟩ :=
    (ev1.and (ev2.and (ev3.and (ev4.and (ev5.and (ev6.and ev7)))))).exists
  -- the two viscosity tests at the maximiser
  set m : ℕ := φs n with hmdef
  set tb : ℝ := (W m).1.1 with htbdef
  set cb : ℝ := (W m).1.2 with hcbdef
  set sb : ℝ := (W m).2.1 with hsbdef
  set xb : ℝ := (W m).2.2 with hxbdef
  have hεm : ε m ≠ 0 := ne_of_gt (hεpos m)
  have hmaxpair : ∀ a b s x : ℝ, ((a, b) : ℝ × ℝ) ∈ Q → ((s, x) : ℝ × ℝ) ∈ Q →
      u a b - η * a - v s x - ((a - s) ^ 2 + (b - x) ^ 2) / (2 * ε m)
        ≤ u tb cb - η * tb - v sb xb - ((tb - sb) ^ 2 + (cb - xb) ^ 2) / (2 * ε m) := by
    intro a b s x ha hs
    exact hWmax' m ((a, b), (s, x)) (Set.mk_mem_prod ha hs)
  have hlin : ∀ s : ℝ, HasDerivAt (fun σ : ℝ ↦ η * σ) η s := fun s ↦ by
    simpa using (hasDerivAt_id s).const_mul η
  have hsubineq := hsub (fun t c ↦ v sb xb + ((t - sb) ^ 2 + (c - xb) ^ 2) / (2 * ε m) + η * t)
    (fun s _ ↦ (s - sb) / ε m + η) (fun _ x ↦ (x - xb) / ε m) tb cb
    ⟨h1, (hWQ m).1.1.2⟩ ⟨(hWQ m).1.2.1, h3⟩
    (fun s x ↦ (hasDerivAt_quadPos sb xb (ε m) (v sb xb) hεm s x).add (hlin s))
    (fun s x ↦ (hasDerivAt_quadPos2 sb xb (ε m) (v sb xb) hεm s x).add_const (η * s))
    (by fun_prop) (by fun_prop) (by
      intro q hq
      have h := hmaxpair q.1 q.2 sb xb hq (hWQ m).2
      change u q.1 q.2 - (v sb xb + ((q.1 - sb) ^ 2 + (q.2 - xb) ^ 2) / (2 * ε m) + η * q.1)
        ≤ u tb cb - (v sb xb + ((tb - sb) ^ 2 + (cb - xb) ^ 2) / (2 * ε m) + η * tb)
      linarith)
  obtain ⟨hP, hsubH⟩ := hsubineq.1 h5
  have hsuperineq := hsuper
    (fun s x ↦ u tb cb - η * tb - ((tb - s) ^ 2 + (cb - x) ^ 2) / (2 * ε m))
    (fun s _ ↦ (tb - s) / ε m) (fun _ x ↦ (cb - x) / ε m) sb xb
    ⟨h2, (hWQ m).2.1.2⟩ ⟨(hWQ m).2.2.1, h4⟩
    (fun s x ↦ hasDerivAt_quadNeg tb cb (ε m) (u tb cb - η * tb) hεm s x)
    (fun s x ↦ hasDerivAt_quadNeg2 tb cb (ε m) (u tb cb - η * tb) hεm s x)
    (by fun_prop) (by fun_prop) (by
      intro q hq
      have h := hmaxpair tb cb q.1 q.2 (hWQ m).1 hq
      change v sb xb - (u tb cb - η * tb - ((tb - sb) ^ 2 + (cb - xb) ^ 2) / (2 * ε m))
        ≤ v q.1 q.2 - (u tb cb - η * tb - ((tb - q.1) ^ 2 + (cb - q.2) ^ 2) / (2 * ε m))
      linarith) hP
  -- the structural contradiction: the singular terms have the right sign
  unfold singularH at hsubH hsuperineq
  set p : ℝ := (cb - xb) / ε m with hpdef
  have hsplit : B cb * (u tb cb - μ cb) / p - B xb * (v sb xb - μ xb) / p
      = (B cb * (u tb cb - μ cb) - B xb * (v sb xb - μ xb)) / p := by ring
  have hq : 0 < (B cb * (u tb cb - μ cb) - B xb * (v sb xb - μ xb)) / p := div_pos h7 hP
  linarith

end OptimizationDynamics.TransportDamping
