/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OptimizationDynamics.Transport.EmpiricalWasserstein
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Transport.PropagationOfChaos

/-!
# Continuous-Time McKean–Vlasov Path-Space Propagation of Chaos

This module establishes Sznitman's continuous-time path-space propagation of chaos theorem
(`23.21` / `20.04` continuous) on any separable Hilbert space `H`:

* `continuous_gronwall_le_exp`: integral Gronwall inequality on `[0, T]` with exponential kernel.
* `continuous_gronwall_const_le_exp`: constant-inhomogeneity exponential Gronwall bound.
* `continuous_mckeanVlasov_pathSpace_chaos`: pathwise Gronwall bound and uniform-in-time `L²`
  path-space propagation of chaos
  `E[sup_{t ∈ [0, T]} (1/N) ∑ᵢ ‖X^i_t - X̄^i_t‖²] → 0` as `N → ∞`, where `(X^i, X̄^i)`
  are synchronously coupled interacting and i.i.d. McKean–Vlasov particle families on `[0, T]`.
-/

public section

open scoped Topology NNReal MeasureTheory ENNReal BigOperators
open MeasureTheory ProbabilityTheory Filter

namespace OptimizationDynamics.Transport

section ContinuousGronwallAndSup

/-- Continuous clamping onto `[0, T]` for `0 ≤ T`. -/
noncomputable def clampIcc (T s : ℝ) : ℝ := max 0 (min s T)

lemma continuous_clampIcc (T : ℝ) : Continuous (clampIcc T) :=
  continuous_const.max (continuous_id.min continuous_const)

lemma clampIcc_mem_Icc {T s : ℝ} (hT : 0 ≤ T) : clampIcc T s ∈ Set.Icc 0 T :=
  ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩

lemma clampIcc_eq_self {T s : ℝ} (hs : s ∈ Set.Icc 0 T) : clampIcc T s = s := by
  simp only [clampIcc, min_eq_left hs.2, max_eq_right hs.1]

/-- Integral Gronwall inequality on `[0, T]`: if `φ, g` are continuous on `[0, T]`, `0 ≤ C`,
and `φ t ≤ g t + C * ∫ s in 0..t, φ s` for all `t ∈ [0, T]`, then
`φ t ≤ g t + C * ∫ s in 0..t, Real.exp (C * (t - s)) * g s`. -/
theorem continuous_gronwall_le_exp {T C : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C)
    {φ g : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Icc 0 T)) (hg : ContinuousOn g (Set.Icc 0 T))
    (hgr : ∀ t ∈ Set.Icc 0 T, φ t ≤ g t + C * ∫ s in (0 : ℝ)..t, φ s) :
    ∀ t ∈ Set.Icc 0 T,
      φ t ≤ g t + C * ∫ s in (0 : ℝ)..t, Real.exp (C * (t - s)) * g s := by
  let φe : ℝ → ℝ := fun s ↦ φ (clampIcc T s)
  let ge : ℝ → ℝ := fun s ↦ g (clampIcc T s)
  have hφe_cont : Continuous φe :=
    hφ.comp_continuous (continuous_clampIcc T) (fun _ ↦ clampIcc_mem_Icc hT)
  have hge_cont : Continuous ge :=
    hg.comp_continuous (continuous_clampIcc T) (fun _ ↦ clampIcc_mem_Icc hT)
  let u : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, φe s
  let w : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, Real.exp (-C * s) * ge s
  let Hfun : ℝ → ℝ := fun t ↦ Real.exp (-C * t) * u t - w t
  have hu_deriv (t : ℝ) : HasDerivAt u (φe t) t :=
    intervalIntegral.integral_hasDerivAt_right (hφe_cont.intervalIntegrable 0 t)
      hφe_cont.stronglyMeasurable.stronglyMeasurableAtFilter hφe_cont.continuousAt
  have hw_cont : Continuous fun s ↦ Real.exp (-C * s) * ge s :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul hge_cont
  have hw_deriv (t : ℝ) : HasDerivAt w (Real.exp (-C * t) * ge t) t :=
    intervalIntegral.integral_hasDerivAt_right (hw_cont.intervalIntegrable 0 t)
      hw_cont.stronglyMeasurable.stronglyMeasurableAtFilter hw_cont.continuousAt
  have hH_deriv (t : ℝ) :
      HasDerivAt Hfun (Real.exp (-C * t) * (φe t - ge t - C * u t)) t := by
    have h1 : HasDerivAt (fun x ↦ Real.exp (-C * x)) (Real.exp (-C * t) * (-C)) t := by
      simpa using HasDerivAt.exp ((hasDerivAt_id t).const_mul (-C))
    have h2 : HasDerivAt (fun x ↦ Real.exp (-C * x) * u x)
        ((Real.exp (-C * t) * (-C)) * u t + Real.exp (-C * t) * φe t) t :=
      HasDerivAt.mul h1 (hu_deriv t)
    convert HasDerivAt.sub h2 (hw_deriv t) using 1
    ring
  have hH_cont : ContinuousOn Hfun (Set.Icc 0 T) :=
    (fun t _ ↦ (hH_deriv t).continuousAt.continuousWithinAt)
  have hH_nonpos : ∀ t ∈ interior (Set.Icc 0 T),
      Real.exp (-C * t) * (φe t - ge t - C * u t) ≤ 0 := by
    intro t ht
    have htI : t ∈ Set.Icc 0 T := interior_subset ht
    have hu_eq : u t = ∫ s in (0 : ℝ)..t, φ s := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le htI.1] at hs
      exact congrArg φ (clampIcc_eq_self ⟨hs.1, hs.2.trans htI.2⟩)
    have hle := hgr t htI
    simp only [φe, ge, clampIcc_eq_self htI]
    rw [← hu_eq] at hle
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hH_anti : AntitoneOn Hfun (Set.Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hH_cont
      (fun t ht ↦ (hH_deriv t).hasDerivWithinAt) hH_nonpos
  intro t ht
  have hH0 : Hfun 0 = 0 := by simp [Hfun, u, w]
  have hHt : Hfun t ≤ 0 := hH0 ▸ hH_anti (Set.left_mem_Icc.mpr hT) ht ht.1
  have hu_le : Real.exp (-C * t) * u t ≤ w t := sub_nonpos.mp hHt
  have hu_int_eq : u t = ∫ s in (0 : ℝ)..t, φ s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hs
    exact congrArg φ (clampIcc_eq_self ⟨hs.1, hs.2.trans ht.2⟩)
  have hw_int_eq : w t = ∫ s in (0 : ℝ)..t, Real.exp (-C * s) * g s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hs
    simp only [ge, clampIcc_eq_self ⟨hs.1, hs.2.trans ht.2⟩]
  have hmul : u t ≤ Real.exp (C * t) * ∫ s in (0 : ℝ)..t, Real.exp (-C * s) * g s := by
    rw [← hw_int_eq]
    calc u t = Real.exp (C * t) * (Real.exp (-C * t) * u t) := by
            rw [← mul_assoc, ← Real.exp_add]
            simp
      _ ≤ Real.exp (C * t) * w t := mul_le_mul_of_nonneg_left hu_le (Real.exp_pos _).le
  have hexp_eq : (Real.exp (C * t) * ∫ s in (0 : ℝ)..t, Real.exp (-C * s) * g s) =
      ∫ s in (0 : ℝ)..t, Real.exp (C * (t - s)) * g s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hle := hgr t ht
  rw [← hu_int_eq] at hle
  calc φ t ≤ g t + C * u t := hle
    _ ≤ g t + C * ∫ s in (0 : ℝ)..t, Real.exp (C * (t - s)) * g s := by
        gcongr; exact hmul.trans_eq hexp_eq

/-- Constant-inhomogeneity integral Gronwall bound: if `φ` is continuous on `[0, T]`, `0 ≤ C`,
and `φ t ≤ A + C * ∫ s in 0..t, φ s` on `[0, T]`, then `φ t ≤ A * Real.exp (C * t)`. -/
theorem continuous_gronwall_const_le_exp {T C A : ℝ} (hT : 0 ≤ T) (hC : 0 ≤ C)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Icc 0 T))
    (hgr : ∀ t ∈ Set.Icc 0 T, φ t ≤ A + C * ∫ s in (0 : ℝ)..t, φ s) :
    ∀ t ∈ Set.Icc 0 T, φ t ≤ A * Real.exp (C * t) := by
  let φe : ℝ → ℝ := fun s ↦ φ (clampIcc T s)
  have hφe_cont : Continuous φe :=
    hφ.comp_continuous (continuous_clampIcc T) (fun _ ↦ clampIcc_mem_Icc hT)
  let u : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, φe s
  let Gfun : ℝ → ℝ := fun t ↦ Real.exp (-C * t) * (A + C * u t)
  have hu_deriv (t : ℝ) : HasDerivAt u (φe t) t :=
    intervalIntegral.integral_hasDerivAt_right (hφe_cont.intervalIntegrable 0 t)
      hφe_cont.stronglyMeasurable.stronglyMeasurableAtFilter hφe_cont.continuousAt
  have hG_deriv (t : ℝ) :
      HasDerivAt Gfun (C * Real.exp (-C * t) * (φe t - (A + C * u t))) t := by
    have h1 : HasDerivAt (fun x ↦ Real.exp (-C * x)) (Real.exp (-C * t) * (-C)) t := by
      simpa using HasDerivAt.exp ((hasDerivAt_id t).const_mul (-C))
    have h2 : HasDerivAt (fun x ↦ A + C * u x) (C * φe t) t := by
      simpa using HasDerivAt.const_add A (HasDerivAt.const_mul C (hu_deriv t))
    convert HasDerivAt.mul h1 h2 using 1
    ring
  have hG_anti : AntitoneOn Gfun (Set.Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (fun t _ ↦ (hG_deriv t).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hG_deriv t).hasDerivWithinAt) fun t ht ↦ by
        have htI : t ∈ Set.Icc 0 T := interior_subset ht
        have hu_eq : u t = ∫ s in (0 : ℝ)..t, φ s := by
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [Set.uIcc_of_le htI.1] at hs
          exact congrArg φ (clampIcc_eq_self ⟨hs.1, hs.2.trans htI.2⟩)
        have hle := hgr t htI
        simp only [φe, clampIcc_eq_self htI]
        rw [← hu_eq] at hle
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg hC (Real.exp_pos _).le) (sub_nonpos.mpr hle)
  intro t ht
  have hG0 : Gfun 0 = A := by simp [Gfun, u]
  have hGt : Gfun t ≤ A := hG0 ▸ hG_anti (Set.left_mem_Icc.mpr hT) ht ht.1
  have hu_eq : u t = ∫ s in (0 : ℝ)..t, φ s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hs
    exact congrArg φ (clampIcc_eq_self ⟨hs.1, hs.2.trans ht.2⟩)
  have hmain : A + C * u t ≤ A * Real.exp (C * t) := by
    calc A + C * u t = Real.exp (C * t) * Gfun t := by
            dsimp only [Gfun]
            rw [← mul_assoc, ← Real.exp_add]
            simp
      _ ≤ Real.exp (C * t) * A := mul_le_mul_of_nonneg_left hGt (Real.exp_pos _).le
      _ = A * Real.exp (C * t) := mul_comm _ _
  exact (hgr t ht).trans (by rw [← hu_eq]; exact hmain)

lemma sq_integral_le_mul_integral_sq {a b : ℝ} (hab : a ≤ b) {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) (hf2 : IntervalIntegrable (fun x ↦ f x ^ 2) volume a b) :
    (∫ x in a..b, f x) ^ 2 ≤ (b - a) * ∫ x in a..b, f x ^ 2 := by
  let μab : Measure ℝ := volume.restrict (Set.Ioc a b)
  have : IsFiniteMeasure μab := ⟨by simp [μab, Real.volume_Ioc]⟩
  have hf_int : Integrable (fun x ↦ |f x|) μab := (intervalIntegrable_iff_integrableOn_Ioc_of_le
    hab).mp hf.abs
  have hf2_int : Integrable (fun x ↦ |f x| ^ 2) μab := by
    simp only [_root_.sq_abs]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hf2
  have hcs := integral_mul_le_sqrt_mul_sqrt μab (f := fun _ ↦ (1 : ℝ)) (g := fun x ↦ |f x|)
    (integrable_const _) hf2_int (by simpa only [one_mul] using hf_int)
    (fun _ ↦ zero_le_one) (fun _ ↦ abs_nonneg _)
  have h1_eq : (∫ _ : ℝ, (1 : ℝ) ^ 2 ∂μab) = b - a := by
    simp only [one_pow, integral_const, smul_eq_mul, mul_one, μab, Measure.real,
      Measure.restrict_apply_univ, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  have hf_eq : (∫ x, (1 : ℝ) * |f x| ∂μab) = ∫ x in a..b, |f x| := by
    dsimp only [μab]
    rw [intervalIntegral.integral_of_le hab]
    simp_rw [one_mul]
  have hf2_eq : (∫ x, |f x| ^ 2 ∂μab) = ∫ x in a..b, f x ^ 2 := by
    dsimp only [μab]
    rw [intervalIntegral.integral_of_le hab]
    simp_rw [_root_.sq_abs]
  rw [h1_eq, hf_eq, hf2_eq] at hcs
  have hpow := pow_le_pow_left₀ (abs_nonneg _)
    ((intervalIntegral.abs_integral_le_integral_abs hab).trans hcs) 2
  rw [_root_.sq_abs, mul_pow, Real.sq_sqrt (sub_nonneg.mpr hab),
    Real.sq_sqrt (intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _)] at hpow
  exact hpow

/-- If `f` is continuous on `[0, T]` (`0 ≤ T`) and `s : ℕ → Set.Icc 0 T` has dense range, then
`sSup (f '' Set.Icc 0 T) = ⨆ k : ℕ, f (s k)`. -/
lemma sSup_image_Icc_eq_ciSup {T : ℝ} (hT : 0 ≤ T) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 T)) (s : ℕ → Set.Icc 0 T) (hs : DenseRange s) :
    sSup (f '' Set.Icc 0 T) = ⨆ k : ℕ, f (s k) := by
  have hne : (Set.Icc 0 T).Nonempty := Set.nonempty_Icc.mpr hT
  have hcomp : IsCompact (f '' Set.Icc 0 T) := isCompact_Icc.image_of_continuousOn hf
  have hbdd : BddAbove (f '' Set.Icc 0 T) := hcomp.bddAbove
  have hbdd_seq : BddAbove (Set.range fun k : ℕ ↦ f (s k)) := by
    obtain ⟨M, hM⟩ := hbdd
    exact ⟨M, by rintro _ ⟨k, rfl⟩; exact hM ⟨(s k : ℝ), (s k).2, rfl⟩⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le (hne.image f) ?_
    rintro _ ⟨t, ht, rfl⟩
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    rw [Metric.continuousOn_iff] at hf
    obtain ⟨δ, hδ, hδf⟩ := hf t ht ε hε
    obtain ⟨k, hk⟩ := hs.exists_dist_lt (⟨t, ht⟩ : Set.Icc 0 T) hδ
    have hk_dist : dist (s k : ℝ) t < δ := by simpa [Subtype.dist_eq, dist_comm] using hk
    have hclose := hδf (s k : ℝ) (s k).2 hk_dist
    rw [Real.dist_eq, abs_lt] at hclose
    have hle_sup : f (s k) ≤ ⨆ j : ℕ, f (s j) := le_ciSup hbdd_seq k
    linarith
  · exact ciSup_le fun k ↦ le_csSup hbdd ⟨(s k : ℝ), (s k).2, rfl⟩

end ContinuousGronwallAndSup

section ContinuousMcKeanVlasov

universe u

variable {H : Type u}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
  [Fact ((1 : ℝ) ≤ 2)]

/-- Continuous-time Lipschitz McKean–Vlasov drift specification on `[0, T]` with finite
uniform `L²`-moment law trajectory `t ↦ μ_t`. -/
structure ContinuousMcKeanVlasov (H : Type u)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    [Fact ((1 : ℝ) ≤ 2)] where
  /-- Time horizon `T ≥ 0`. -/
  T : ℝ
  hT : 0 ≤ T
  /-- Mean-field drift `b(t, x, μ)`. -/
  b : ℝ → H → WassersteinPProbability 2 (0 : H) → H
  /-- State Lipschitz constant on `[0, T]`. -/
  Lx : ℝ
  /-- Mean-field `W₂` Lipschitz constant on `[0, T]`. -/
  Lμ : ℝ
  hLx : 0 ≤ Lx
  hLμ : 0 ≤ Lμ
  hb_lip : ∀ t ∈ Set.Icc 0 T, ∀ x y μ μ',
    ‖b t x μ - b t y μ'‖ ≤ Lx * ‖x - y‖ + Lμ * dist μ μ'
  /-- Deterministic McKean–Vlasov law curve `t ↦ μ_t ∈ P₂(H)`. -/
  μ : ℝ → WassersteinPProbability 2 (0 : H)
  hμ_cont : Continuous μ
  /-- Uniform second-moment bound along `t ∈ [0, T]`. -/
  M2 : ℝ
  hM2 : 0 ≤ M2
  hμ_mom : ∀ t ∈ Set.Icc 0 T,
    (∫ x : H, dist x 0 ^ 2 ∂((μ t).toProbabilityMeasure : Measure H)) ≤ M2

/-- Family of synchronously coupled continuous-time `N`-particle systems (`N = n + 1`) and
i.i.d. McKean–Vlasov trajectories on `[0, T]`, where common idiosyncratic noise paths cancel in
differences `X^i_t - X̄^i_t = ∫₀ᵗ (b(s, X^i_s, μ̂^N_s) - b(s, X̄^i_s, μ_s)) ds`. -/
structure SynchronousCouplingFamily {H : Type u}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    [Fact ((1 : ℝ) ≤ 2)] (sys : ContinuousMcKeanVlasov H) where
  /-- Underlying probability space `(Ω n, P n)` for the `N = n + 1`-particle system. -/
  Ω : ℕ → Type*
  [instMeas : ∀ n, MeasurableSpace (Ω n)]
  /-- Underlying probability measure on `Ω n`. -/
  P : ∀ n, Measure (Ω n)
  [instProb : ∀ n, IsProbabilityMeasure (P n)]
  /-- Interacting `N`-particle trajectories `(X^0_t, ..., X^{n}_t)`. -/
  X : ∀ n : ℕ, ℝ → Ω n → (Fin (n + 1) → H)
  /-- Synchronous i.i.d. McKean–Vlasov trajectories `(X̄^0_t, ..., X̄^{n}_t)`. -/
  Xbar : ∀ n : ℕ, ℝ → Ω n → (Fin (n + 1) → H)
  hX_cont : ∀ n ω, Continuous (fun t ↦ X n t ω)
  hXbar_cont : ∀ n ω, Continuous (fun t ↦ Xbar n t ω)
  hX_meas : ∀ n t, Measurable (X n t)
  hXbar_meas : ∀ n t, Measurable (Xbar n t)
  hXbar_law : ∀ n, ∀ t ∈ Set.Icc 0 sys.T,
    (P n).map (Xbar n t) =
      Measure.pi fun _ : Fin (n + 1) ↦ ((sys.μ t).toProbabilityMeasure : Measure H)
  hdrift_cont : ∀ n ω (i : Fin (n + 1)),
    Continuous (fun s ↦
      sys.b s (X n s ω i) (empiricalW2 (0 : H) (X n s ω)) -
        sys.b s (Xbar n s ω i) (sys.μ s))
  hsync_eq : ∀ n ω (i : Fin (n + 1)), ∀ t ∈ Set.Icc 0 sys.T,
    X n t ω i - Xbar n t ω i =
      ∫ s in (0 : ℝ)..t,
        (sys.b s (X n s ω i) (empiricalW2 (0 : H) (X n s ω)) -
          sys.b s (Xbar n s ω i) (sys.μ s))

attribute [instance] SynchronousCouplingFamily.instMeas SynchronousCouplingFamily.instProb

omit [InnerProductSpace ℝ H] in
private lemma uniform_empirical_w2_sq_le
    {N : ℕ} [NeZero N] {M2 : ℝ} (μ : WassersteinPProbability 2 (0 : H))
    (hμ : (∫ x : H, dist x 0 ^ 2 ∂(μ.toProbabilityMeasure : Measure H)) ≤ M2) :
    (∫ x : Fin N → H, dist (empiricalW2 (0 : H) x) μ ^ 2
      ∂Measure.pi fun _ : Fin N ↦ (μ.toProbabilityMeasure : Measure H)) ≤ 4 * M2 := by
  let Pμ : Measure (Fin N → H) := Measure.pi fun _ : Fin N ↦ (μ.toProbabilityMeasure : Measure H)
  let diracO := WassersteinPProbability.dirac (p := 2) (by norm_num) (0 : H) (0 : H)
  have hmom : Integrable (fun x : H ↦ dist x 0 ^ 2) (μ.toProbabilityMeasure : Measure H) :=
    integrable_dist_sq_of_w2 μ
  have hdist_dirac : dist diracO μ ^ 2 ≤ M2 := by
    let π := (diracO.toProbabilityMeasure : Measure H).prod (μ.toProbabilityMeasure : Measure H)
    have hcoup : IsCoupling π (diracO.toProbabilityMeasure : Measure H)
        (μ.toProbabilityMeasure : Measure H) :=
      ⟨Measure.fst_prod, Measure.snd_prod⟩
    have hcost := wassersteinPCost_le_lintegral (p := (2 : ℝ)) hcoup
    have hlin : (∫⁻ z : H × H, edist z.1 z.2 ^ (2 : ℝ) ∂π) =
        ∫⁻ y : H, edist (0 : H) y ^ (2 : ℝ) ∂(μ.toProbabilityMeasure : Measure H) := by
      have hdir : (diracO.toProbabilityMeasure : Measure H) = Measure.dirac (0 : H) := rfl
      rw [lintegral_prod _ (by fun_prop)]
      simp only [hdir, lintegral_dirac]
    have hreal : dist diracO μ ^ 2 ≤
        ∫ y : H, dist y 0 ^ 2 ∂(μ.toProbabilityMeasure : Measure H) := by
      have hdr := WassersteinPProbability.dist_rpow_eq_cost diracO μ
      norm_num at hdr
      rw [hdr]
      have hle_ofReal : (∫⁻ y : H, edist (0 : H) y ^ (2 : ℝ)
          ∂(μ.toProbabilityMeasure : Measure H)) =
          ENNReal.ofReal (∫ y : H, dist y 0 ^ 2 ∂(μ.toProbabilityMeasure : Measure H)) := by
        have heq : (fun y : H ↦ edist (0 : H) y ^ (2 : ℝ)) =
            fun y ↦ ENNReal.ofReal (dist y 0 ^ 2) := by
          funext y; rw [dist_comm, edist_dist, ENNReal.rpow_two, ENNReal.ofReal_pow dist_nonneg]
        simp_rw [heq]
        rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
            hmom.aestronglyMeasurable, ENNReal.ofReal_toReal]
        exact ((hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ sq_nonneg _)).mp
          hmom.hasFiniteIntegral).ne
      have hbound := ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (hcost.trans_eq (hlin.trans hle_ofReal))
      rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)] at hbound
    exact hreal.trans hμ
  have heq_o : empiricalW2 (0 : H) (fun _ : Fin N ↦ (0 : H)) = diracO := by
    apply WassersteinPProbability.ext; apply ProbabilityMeasure.toMeasure_injective
    ext s hs; rw [empiricalW2_toProbabilityMeasure, empiricalMeasure_apply _ hs]
    change _ = (Measure.dirac (0 : H) : Measure H) s
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
    simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Measure.dirac_apply' _ hs]
    by_cases h0 : (0 : H) ∈ s
    · simp only [Set.indicator_of_mem h0, Pi.one_apply, mul_one]
      rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_mul (inv_nonneg.mpr hNpos.le),
        inv_mul_cancel₀ hNpos.ne', ENNReal.ofReal_one]
    · simp only [Set.indicator_of_notMem h0, mul_zero]
  have hdom_j (j : Fin N) : Integrable (fun x : Fin N → H ↦ dist (x j) 0 ^ 2) Pμ := by
    refine ⟨((measurable_pi_apply j).dist measurable_const |>.pow_const
        2).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have hm := (measurePreserving_eval
      (fun _ : Fin N ↦ (μ.toProbabilityMeasure : Measure H)) j).map_eq
    have hlm := lintegral_map (μ := Pμ) (g := Function.eval j)
      (by fun_prop : Measurable fun y : H ↦ ‖dist y 0 ^ 2‖ₑ) (measurable_pi_apply j)
    rw [hm] at hlm
    change (∫⁻ x : Fin N → H, ‖dist (x j) 0 ^ 2‖ₑ ∂Pμ) < ∞
    rw [← hlm]
    exact hmom.hasFiniteIntegral
  have hint_j (j : Fin N) :
      (∫ x : Fin N → H, dist (x j) 0 ^ 2 ∂Pμ) =
        ∫ y : H, dist y 0 ^ 2 ∂(μ.toProbabilityMeasure : Measure H) := by
    have hm := (measurePreserving_eval
      (fun _ : Fin N ↦ (μ.toProbabilityMeasure : Measure H)) j).map_eq
    have him := integral_map (μ := Pμ) (φ := Function.eval j)
      (measurable_pi_apply j).aemeasurable
      (by fun_prop : Measurable fun y : H ↦ dist y 0 ^ 2).aestronglyMeasurable
    rw [hm] at him
    exact him.symm
  have havg_int : Integrable (fun x : Fin N → H ↦
      2 * ((N : ℝ)⁻¹ * ∑ j : Fin N, dist (x j) 0 ^ 2) + 2 * dist diracO μ ^ 2) Pμ :=
    ((integrable_finsetSum _ fun j _ ↦ hdom_j j).const_mul _ |>.const_mul _).add
      (integrable_const _)
  have hemp_int : Integrable (fun x : Fin N → H ↦ dist (empiricalW2 (0 : H) x) μ ^ 2) Pμ := by
    refine havg_int.mono' (((continuous_empiricalW2 (0 : H)).dist continuous_const).pow
        2).aestronglyMeasurable (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hdx0 := empiricalW2_dist_sq_le_avg (0 : H) x (fun _ : Fin N ↦ 0)
    rw [heq_o] at hdx0
    have htri := dist_triangle (empiricalW2 (0 : H) x) diracO μ
    have hsq2 (a₁ a₂ : ℝ) : (a₁ + a₂) ^ 2 ≤ 2 * (a₁ ^ 2 + a₂ ^ 2) := by
      nlinarith [sq_nonneg (a₁ - a₂)]
    linarith [pow_le_pow_left₀ dist_nonneg htri 2,
      hsq2 (dist (empiricalW2 (0 : H) x) diracO) (dist diracO μ)]
  have hpw (x : Fin N → H) :
      dist (empiricalW2 (0 : H) x) μ ^ 2 ≤
        2 * ((N : ℝ)⁻¹ * ∑ j : Fin N, dist (x j) 0 ^ 2) + 2 * dist diracO μ ^ 2 := by
    have hdx0 := empiricalW2_dist_sq_le_avg (0 : H) x (fun _ : Fin N ↦ 0)
    rw [heq_o] at hdx0
    have htri := dist_triangle (empiricalW2 (0 : H) x) diracO μ
    have hsq2 (a₁ a₂ : ℝ) : (a₁ + a₂) ^ 2 ≤ 2 * (a₁ ^ 2 + a₂ ^ 2) := by
      nlinarith [sq_nonneg (a₁ - a₂)]
    linarith [pow_le_pow_left₀ dist_nonneg htri 2,
      hsq2 (dist (empiricalW2 (0 : H) x) diracO) (dist diracO μ)]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  calc ∫ x : Fin N → H, dist (empiricalW2 (0 : H) x) μ ^ 2 ∂Pμ
      ≤ ∫ x : Fin N → H, (2 * ((N : ℝ)⁻¹ * ∑ j : Fin N, dist (x j) 0 ^ 2) +
          2 * dist diracO μ ^ 2) ∂Pμ := integral_mono hemp_int havg_int hpw
    _ = 2 * ((N : ℝ)⁻¹ * ∑ j : Fin N, ∫ x : Fin N → H, dist (x j) 0 ^ 2 ∂Pμ) +
          2 * dist diracO μ ^ 2 := by
        rw [integral_add ((integrable_finsetSum _ fun j _ ↦ hdom_j j).const_mul _ |>.const_mul _)
            (integrable_const _),
          integral_const_mul, integral_const_mul, integral_finsetSum _ fun j _ ↦ hdom_j j,
          integral_const, smul_eq_mul, show Pμ.real Set.univ = 1 from by simp [Measure.real],
          one_mul]
    _ = 2 * (∫ y : H, dist y 0 ^ 2 ∂(μ.toProbabilityMeasure : Measure H)) +
          2 * dist diracO μ ^ 2 := by
        simp_rw [hint_j, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        field_simp [hNpos.ne']
    _ ≤ 2 * M2 + 2 * M2 := by gcongr
    _ = 4 * M2 := by ring

/-- **Continuous-time path-space propagation of chaos** ([sznitman1991], Chapter I, Theorem 1.4):
for any family of synchronously coupled continuous-time `N`-particle systems `(X^i, X̄^i)` on
`[0, T]` with Lipschitz drift and uniformly `L²`-bounded McKean–Vlasov law `t ↦ μ_t`:
1. Every sample path satisfies the uniform Gronwall bound
   `sup_{t ∈ [0, T]} (1/N) ∑ᵢ ‖X^i_t - X̄^i_t‖² ≤ C_E * ∫₀ᵀ W₂(μ̂^N(X̄_s), μ_s)² ds`,
   with `C_E = 3 T L_μ² exp(3 T (L_x² + L_μ²) T)`.
2. The expected uniform-in-time path-space `L²` particle error converges to `0` as `N → ∞`:
   `E[sup_{t ∈ [0, T]} (1/(n+1)) ∑ᵢ ‖X^i_t - X̄^i_t‖²] → 0`.

This formalization differs from [sznitman1991] by formulating synchronous coupling on separable
Hilbert spaces `H` via the pathwise integral identity after common additive noise cancellation,
rather than constructing finite-dimensional Itô SDEs explicitly, while retaining the full
path-space `sup_{t ∈ [0, T]}` chaos estimate. -/
@[main_result, cite sznitman1991
  "Chapter I, Theorem 1.4 (Continuous-time path-space propagation of chaos)"
  (relation := adapted)]
theorem continuous_mckeanVlasov_pathSpace_chaos (sys : ContinuousMcKeanVlasov H)
    (fam : SynchronousCouplingFamily sys) :
    (∀ (n : ℕ) ω,
      sSup ((fun t ↦ (n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1),
        ‖fam.X n t ω i - fam.Xbar n t ω i‖ ^ 2) '' Set.Icc 0 sys.T) ≤
        (3 * sys.T * sys.Lμ ^ 2 * Real.exp (3 * sys.T * (sys.Lx ^ 2 + sys.Lμ ^ 2) * sys.T)) *
          ∫ s in (0 : ℝ)..sys.T,
            dist (empiricalW2 (0 : H) (fam.Xbar n s ω)) (sys.μ s) ^ 2) ∧
    Tendsto (fun n : ℕ ↦
      ∫ ω : fam.Ω n,
        sSup ((fun t ↦ (n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1),
          ‖fam.X n t ω i - fam.Xbar n t ω i‖ ^ 2) '' Set.Icc 0 sys.T) ∂(fam.P n))
      atTop (𝓝 0) := by
  let C1 : ℝ := 3 * sys.T * (sys.Lx ^ 2 + sys.Lμ ^ 2)
  let C2 : ℝ := 3 * sys.T * sys.Lμ ^ 2
  let Cexp : ℝ := C2 * Real.exp (C1 * sys.T)
  have hC1 : 0 ≤ C1 := by
    refine mul_nonneg (mul_nonneg (by norm_num) sys.hT) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hC2 : 0 ≤ C2 := mul_nonneg (mul_nonneg (by norm_num) sys.hT) (sq_nonneg _)
  have hCexp : 0 ≤ Cexp := mul_nonneg hC2 (Real.exp_pos _).le
  have hpath (n : ℕ) (ω : fam.Ω n) :
      sSup ((fun t ↦ (n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1),
        ‖fam.X n t ω i - fam.Xbar n t ω i‖ ^ 2) '' Set.Icc 0 sys.T) ≤
        Cexp * ∫ s in (0 : ℝ)..sys.T,
          dist (empiricalW2 (0 : H) (fam.Xbar n s ω)) (sys.μ s) ^ 2 := by
    let φ : ℝ → ℝ := fun t ↦
      (n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1), ‖fam.X n t ω i - fam.Xbar n t ω i‖ ^ 2
    let eEmp : ℝ → ℝ := fun s ↦ dist (empiricalW2 (0 : H) (fam.Xbar n s ω)) (sys.μ s) ^ 2
    have hφ_cont : Continuous φ :=
      continuous_const.mul (continuous_finsetSum _ fun i _ ↦
        (((continuous_apply i).comp (fam.hX_cont n ω)).sub
          ((continuous_apply i).comp (fam.hXbar_cont n ω))).norm.pow 2)
    have heEmp_cont : Continuous eEmp :=
      (((continuous_empiricalW2 (0 : H)).comp (fam.hXbar_cont n ω)).dist sys.hμ_cont).pow 2
    let A : ℝ := C2 * ∫ s in (0 : ℝ)..sys.T, eEmp s
    have hA : 0 ≤ A := mul_nonneg hC2
      (intervalIntegral.integral_nonneg sys.hT fun _ _ ↦ sq_nonneg _)
    have hgron_cond (t : ℝ) (ht : t ∈ Set.Icc 0 sys.T) :
        φ t ≤ A + C1 * ∫ s in (0 : ℝ)..t, φ s := by
      have hi_le (i : Fin (n + 1)) :
          ‖fam.X n t ω i - fam.Xbar n t ω i‖ ^ 2 ≤
            3 * sys.T * ∫ s in (0 : ℝ)..t,
              (sys.Lx ^ 2 * ‖fam.X n s ω i - fam.Xbar n s ω i‖ ^ 2 +
                sys.Lμ ^ 2 * φ s + sys.Lμ ^ 2 * eEmp s) := by
        let g : ℝ → ℝ := fun s ↦
          sys.Lx * ‖fam.X n s ω i - fam.Xbar n s ω i‖ +
            sys.Lμ * Real.sqrt (φ s) + sys.Lμ * Real.sqrt (eEmp s)
        have hg_cont : Continuous g := by
          refine ((continuous_const.mul (((continuous_apply i).comp (fam.hX_cont n ω)).sub
              ((continuous_apply i).comp (fam.hXbar_cont n ω))).norm).add
              (continuous_const.mul hφ_cont.sqrt)).add
              (continuous_const.mul heEmp_cont.sqrt)
        have hdiff_eq := fam.hsync_eq n ω i t ht
        have hnorm_int : ‖fam.X n t ω i - fam.Xbar n t ω i‖ ≤ ∫ s in (0 : ℝ)..t, g s := by
          rw [hdiff_eq]
          have h1 := intervalIntegral.norm_integral_le_integral_norm
            (μ := volume) (a := (0 : ℝ)) (b := t) (f := fun s ↦
              sys.b s (fam.X n s ω i) (empiricalW2 (0 : H) (fam.X n s ω)) -
                sys.b s (fam.Xbar n s ω i) (sys.μ s)) ht.1
          have h2 : (∫ s in (0 : ℝ)..t,
              ‖sys.b s (fam.X n s ω i) (empiricalW2 (0 : H) (fam.X n s ω)) -
                sys.b s (fam.Xbar n s ω i) (sys.μ s)‖) ≤ ∫ s in (0 : ℝ)..t, g s := by
            refine intervalIntegral.integral_mono_on ht.1
              ((fam.hdrift_cont n ω i).norm.intervalIntegrable 0 t)
              (hg_cont.intervalIntegrable 0 t) fun s hs ↦ ?_
            have hsI : s ∈ Set.Icc 0 sys.T := ⟨hs.1, hs.2.trans ht.2⟩
            have hlip := sys.hb_lip s hsI (fam.X n s ω i) (fam.Xbar n s ω i)
              (empiricalW2 (0 : H) (fam.X n s ω)) (sys.μ s)
            have htri := dist_triangle (empiricalW2 (0 : H) (fam.X n s ω))
              (empiricalW2 (0 : H) (fam.Xbar n s ω)) (sys.μ s)
            have havg : dist (empiricalW2 (0 : H) (fam.X n s ω))
                (empiricalW2 (0 : H) (fam.Xbar n s ω)) ≤ Real.sqrt (φ s) := by
              have hsq := empiricalW2_dist_sq_le_avg (0 : H) (fam.X n s ω) (fam.Xbar n s ω)
              simp_rw [dist_eq_norm] at hsq
              push_cast at hsq
              exact Real.le_sqrt_of_sq_le hsq
            have hsqrt_e : dist (empiricalW2 (0 : H) (fam.Xbar n s ω)) (sys.μ s) =
                Real.sqrt (eEmp s) :=
              (Real.sqrt_sq dist_nonneg).symm
            have := mul_le_mul_of_nonneg_left (htri.trans (add_le_add havg hsqrt_e.le)) sys.hLμ
            linarith
          exact h1.trans h2
        have hsq_pow := pow_le_pow_left₀ (norm_nonneg _) hnorm_int 2
        have hcs := sq_integral_le_mul_integral_sq ht.1 (hg_cont.intervalIntegrable 0 t)
          ((hg_cont.pow 2).intervalIntegrable 0 t)
        have hpt (s : ℝ) : g s ^ 2 ≤
            3 * (sys.Lx ^ 2 * ‖fam.X n s ω i - fam.Xbar n s ω i‖ ^ 2 +
              sys.Lμ ^ 2 * φ s + sys.Lμ ^ 2 * eEmp s) := by
          have hsq3 (a₁ a₂ a₃ : ℝ) : (a₁ + a₂ + a₃) ^ 2 ≤ 3 * (a₁ ^ 2 + a₂ ^ 2 + a₃ ^ 2) := by
            nlinarith [sq_nonneg (a₁ - a₂), sq_nonneg (a₂ - a₃), sq_nonneg (a₃ - a₁)]
          have hsq_phi : Real.sqrt (φ s) ^ 2 = φ s := Real.sq_sqrt (by positivity)
          calc g s ^ 2
              ≤ 3 * ((sys.Lx * ‖fam.X n s ω i - fam.Xbar n s ω i‖) ^ 2 +
                  (sys.Lμ * Real.sqrt (φ s)) ^ 2 + (sys.Lμ * Real.sqrt (eEmp s)) ^ 2) :=
                hsq3 _ _ _
            _ = 3 * (sys.Lx ^ 2 * ‖fam.X n s ω i - fam.Xbar n s ω i‖ ^ 2 +
                  sys.Lμ ^ 2 * φ s + sys.Lμ ^ 2 * eEmp s) := by
                rw [mul_pow, mul_pow, mul_pow, hsq_phi, Real.sq_sqrt (sq_nonneg _)]
        have hpt_int : (∫ s in (0 : ℝ)..t, g s ^ 2) ≤
            3 * ∫ s in (0 : ℝ)..t, (sys.Lx ^ 2 * ‖fam.X n s ω i - fam.Xbar n s ω i‖ ^ 2 +
              sys.Lμ ^ 2 * φ s + sys.Lμ ^ 2 * eEmp s) := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on ht.1 ((hg_cont.pow 2).intervalIntegrable 0 t)
            (((Continuous.const_mul (by
              have hc : Continuous (fun s ↦ ‖fam.X n s ω i - fam.Xbar n s ω i‖ ^ 2) :=
                (((continuous_apply i).comp (fam.hX_cont n ω)).sub
                  ((continuous_apply i).comp (fam.hXbar_cont n ω))).norm.pow 2
              exact ((continuous_const.mul hc).add (continuous_const.mul hφ_cont)).add
                (continuous_const.mul heEmp_cont) :
              Continuous fun s ↦ sys.Lx ^ 2 * ‖fam.X n s ω i - fam.Xbar n s ω i‖ ^ 2 +
                sys.Lμ ^ 2 * φ s + sys.Lμ ^ 2 * eEmp s) 3)).intervalIntegrable 0 t)
            fun s _ ↦ hpt s
        have hsub0 : t - 0 ≤ sys.T := by linarith [ht.2]
        have hint_nn : 0 ≤ ∫ s in (0 : ℝ)..t, g s ^ 2 :=
          intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _
        calc ‖fam.X n t ω i - fam.Xbar n t ω i‖ ^ 2
            ≤ (∫ s in (0 : ℝ)..t, g s) ^ 2 := hsq_pow
          _ ≤ (t - 0) * ∫ s in (0 : ℝ)..t, g s ^ 2 := hcs
          _ ≤ sys.T * ∫ s in (0 : ℝ)..t, g s ^ 2 :=
              mul_le_mul_of_nonneg_right hsub0 hint_nn
          _ ≤ sys.T * (3 * ∫ s in (0 : ℝ)..t,
                (sys.Lx ^ 2 * ‖fam.X n s ω i - fam.Xbar n s ω i‖ ^ 2 +
                  sys.Lμ ^ 2 * φ s + sys.Lμ ^ 2 * eEmp s)) :=
              mul_le_mul_of_nonneg_left hpt_int sys.hT
          _ = 3 * sys.T * ∫ s in (0 : ℝ)..t,
                (sys.Lx ^ 2 * ‖fam.X n s ω i - fam.Xbar n s ω i‖ ^ 2 +
                  sys.Lμ ^ 2 * φ s + sys.Lμ ^ 2 * eEmp s) := by ring
      have hsum_int :
          ((n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1),
            ∫ s in (0 : ℝ)..t,
              (sys.Lx ^ 2 * ‖fam.X n s ω i - fam.Xbar n s ω i‖ ^ 2 +
                sys.Lμ ^ 2 * φ s + sys.Lμ ^ 2 * eEmp s)) =
            (sys.Lx ^ 2 + sys.Lμ ^ 2) * (∫ s in (0 : ℝ)..t, φ s) +
              sys.Lμ ^ 2 * ∫ s in (0 : ℝ)..t, eEmp s := by
        have hint_term (i : Fin (n + 1)) :
            IntervalIntegrable
              (fun s ↦ sys.Lx ^ 2 * ‖fam.X n s ω i - fam.Xbar n s ω i‖ ^ 2 +
                sys.Lμ ^ 2 * φ s + sys.Lμ ^ 2 * eEmp s) volume 0 t :=
          ((((continuous_const.mul ((((continuous_apply i).comp (fam.hX_cont n ω)).sub
            ((continuous_apply i).comp (fam.hXbar_cont n ω))).norm.pow 2)).add
            (continuous_const.mul hφ_cont)).add
            (continuous_const.mul heEmp_cont))).intervalIntegrable 0 t
        rw [← intervalIntegral.integral_finsetSum fun i _ ↦ hint_term i,
          ← intervalIntegral.integral_const_mul]
        have hsimpl : (∫ s in (0 : ℝ)..t, (n + 1 : ℝ)⁻¹ *
            ∑ i : Fin (n + 1), (sys.Lx ^ 2 * ‖fam.X n s ω i - fam.Xbar n s ω i‖ ^ 2 +
              sys.Lμ ^ 2 * φ s + sys.Lμ ^ 2 * eEmp s)) =
            ∫ s in (0 : ℝ)..t, ((sys.Lx ^ 2 + sys.Lμ ^ 2) * φ s + sys.Lμ ^ 2 * eEmp s) := by
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          have hN : (n + 1 : ℝ) ≠ 0 := Nat.cast_add_one_ne_zero n
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
            ← Finset.mul_sum, mul_add]
          push_cast
          dsimp only [φ]
          field_simp [hN]
        rw [hsimpl, intervalIntegral.integral_add
            (f := fun s ↦ (sys.Lx ^ 2 + sys.Lμ ^ 2) * φ s)
            (g := fun s ↦ sys.Lμ ^ 2 * eEmp s)
            ((hφ_cont.const_mul _).intervalIntegrable 0 t)
            ((heEmp_cont.const_mul _).intervalIntegrable 0 t),
          intervalIntegral.integral_const_mul (sys.Lx ^ 2 + sys.Lμ ^ 2) φ,
          intervalIntegral.integral_const_mul (sys.Lμ ^ 2) eEmp]
      have heEmp_mono : (∫ s in (0 : ℝ)..t, eEmp s) ≤ ∫ s in (0 : ℝ)..sys.T, eEmp s :=
        intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
          (ae_of_all _ fun _ ↦ sq_nonneg _) (heEmp_cont.intervalIntegrable 0 sys.T)
      have hNpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      calc φ t ≤ (n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1),
            (3 * sys.T * ∫ s in (0 : ℝ)..t,
              (sys.Lx ^ 2 * ‖fam.X n s ω i - fam.Xbar n s ω i‖ ^ 2 +
                sys.Lμ ^ 2 * φ s + sys.Lμ ^ 2 * eEmp s)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hi_le i) (by positivity)
        _ = 3 * sys.T * ((n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1),
              ∫ s in (0 : ℝ)..t,
                (sys.Lx ^ 2 * ‖fam.X n s ω i - fam.Xbar n s ω i‖ ^ 2 +
                  sys.Lμ ^ 2 * φ s + sys.Lμ ^ 2 * eEmp s)) := by
            rw [← Finset.mul_sum]; ring
        _ = 3 * sys.T * ((sys.Lx ^ 2 + sys.Lμ ^ 2) * (∫ s in (0 : ℝ)..t, φ s) +
              sys.Lμ ^ 2 * ∫ s in (0 : ℝ)..t, eEmp s) := by rw [hsum_int]
        _ = C2 * (∫ s in (0 : ℝ)..t, eEmp s) + C1 * ∫ s in (0 : ℝ)..t, φ s := by
            dsimp only [C1, C2]; ring
        _ ≤ A + C1 * ∫ s in (0 : ℝ)..t, φ s := by
            dsimp only [A]
            gcongr
    have hgron := continuous_gronwall_const_le_exp sys.hT hC1 hφ_cont.continuousOn hgron_cond
    refine csSup_le ((Set.nonempty_Icc.mpr sys.hT).image φ) ?_
    rintro _ ⟨t, ht, rfl⟩
    exact (hgron t ht).trans (by
      calc A * Real.exp (C1 * t) ≤ A * Real.exp (C1 * sys.T) :=
            mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hC1)) hA
        _ = Cexp * ∫ s in (0 : ℝ)..sys.T, eEmp s := by dsimp only [Cexp, A]; ring)
  refine ⟨hpath, ?_⟩
  let φfn (n : ℕ) (t : ℝ) (ω : fam.Ω n) : ℝ :=
    (n + 1 : ℝ)⁻¹ * ∑ i : Fin (n + 1), ‖fam.X n t ω i - fam.Xbar n t ω i‖ ^ 2
  let efn (n : ℕ) (s : ℝ) (ω : fam.Ω n) : ℝ :=
    dist (empiricalW2 (0 : H) (fam.Xbar n s ω)) (sys.μ s) ^ 2
  let μI : Measure ℝ := volume.restrict (Set.Ioc 0 sys.T)
  have hI_fin : IsFiniteMeasure μI := ⟨by simp [μI, Real.volume_Ioc]⟩
  have hφ_meas (n : ℕ) (t : ℝ) : Measurable (φfn n t) :=
    (Finset.measurable_sum _ fun i _ ↦
      (((measurable_pi_apply i).comp (fam.hX_meas n t)).sub
        ((measurable_pi_apply i).comp (fam.hXbar_meas n t))).norm.pow_const 2).const_mul _
  have he_meas_t (n : ℕ) (s : ℝ) : Measurable (efn n s) :=
    ((measurable_empiricalW2_dist (0 : H) (sys.μ s)).comp (fam.hXbar_meas n s)).pow_const 2
  have he_joint_meas (n : ℕ) : Measurable (Function.uncurry (efn n)) :=
    measurable_of_continuous_of_measurable (fun s ω ↦ efn n s ω)
      (fun ω ↦ (((continuous_empiricalW2 (0 : H)).comp (fam.hXbar_cont n ω)).dist
        sys.hμ_cont).pow 2)
      (he_meas_t n)
  have he_exp_bound (n : ℕ) (s : ℝ) (hs : s ∈ Set.Icc 0 sys.T) :
      Integrable (efn n s) (fam.P n) ∧
        (∫ ω : fam.Ω n, efn n s ω ∂(fam.P n)) ≤ 4 * sys.M2 := by
    let Pμ : Measure (Fin (n + 1) → H) :=
      Measure.pi fun _ : Fin (n + 1) ↦ ((sys.μ s).toProbabilityMeasure : Measure H)
    have hlaw : (fam.P n).map (fam.Xbar n s) = Pμ := fam.hXbar_law n s hs
    have hm_w2 : Measurable (fun x : Fin (n + 1) → H ↦
        dist (empiricalW2 (0 : H) x) (sys.μ s) ^ 2) :=
      (measurable_empiricalW2_dist (0 : H) (sys.μ s)).pow_const 2
    have hPμ_int : Integrable (fun x : Fin (n + 1) → H ↦
        dist (empiricalW2 (0 : H) x) (sys.μ s) ^ 2) Pμ := by
      let diracO := WassersteinPProbability.dirac (p := 2) (by norm_num) (0 : H) (0 : H)
      have hmom := integrable_dist_sq_of_w2 (sys.μ s)
      have hdom_j (j : Fin (n + 1)) :
          Integrable (fun x : Fin (n + 1) → H ↦ dist (x j) 0 ^ 2) Pμ := by
        refine ⟨((measurable_pi_apply j).dist measurable_const |>.pow_const
            2).aestronglyMeasurable, ?_⟩
        rw [hasFiniteIntegral_iff_enorm]
        have hm := (measurePreserving_eval
          (fun _ : Fin (n + 1) ↦ ((sys.μ s).toProbabilityMeasure : Measure H)) j).map_eq
        have hlm := lintegral_map (μ := Pμ) (g := Function.eval j)
          (by fun_prop : Measurable fun y : H ↦ ‖dist y 0 ^ 2‖ₑ) (measurable_pi_apply j)
        rw [hm] at hlm
        change (∫⁻ x : Fin (n + 1) → H, ‖dist (x j) 0 ^ 2‖ₑ ∂Pμ) < ∞
        rw [← hlm]
        exact hmom.hasFiniteIntegral
      have hdom : Integrable (fun x : Fin (n + 1) → H ↦
          2 * ((n + 1 : ℝ)⁻¹ * ∑ j : Fin (n + 1), dist (x j) 0 ^ 2) +
            2 * dist diracO (sys.μ s) ^ 2) Pμ :=
        ((integrable_finsetSum _ fun j _ ↦ hdom_j j).const_mul _ |>.const_mul _).add
          (integrable_const _)
      refine hdom.mono' hm_w2.aestronglyMeasurable (.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have heq_o : empiricalW2 (0 : H) (fun _ : Fin (n + 1) ↦ (0 : H)) = diracO := by
        apply WassersteinPProbability.ext; apply ProbabilityMeasure.toMeasure_injective
        ext s₀ hs₀; rw [empiricalW2_toProbabilityMeasure, empiricalMeasure_apply _ hs₀]
        change _ = (Measure.dirac (0 : H) : Measure H) s₀
        have hNpos : (0 : ℝ) < ↑(n + 1) := by positivity
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Measure.dirac_apply' _ hs₀]
        by_cases h0 : (0 : H) ∈ s₀
        · simp only [Set.indicator_of_mem h0, Pi.one_apply, mul_one]
          rw [← ENNReal.ofReal_natCast (n + 1), ← ENNReal.ofReal_mul (inv_nonneg.mpr hNpos.le),
            inv_mul_cancel₀ hNpos.ne', ENNReal.ofReal_one]
        · simp only [Set.indicator_of_notMem h0, mul_zero]
      have hdx0 := empiricalW2_dist_sq_le_avg (0 : H) x (fun _ : Fin (n + 1) ↦ 0)
      rw [heq_o] at hdx0
      push_cast at hdx0
      have htri := dist_triangle (empiricalW2 (0 : H) x) diracO (sys.μ s)
      have hsq2 (a₁ a₂ : ℝ) : (a₁ + a₂) ^ 2 ≤ 2 * (a₁ ^ 2 + a₂ ^ 2) := by
        nlinarith [sq_nonneg (a₁ - a₂)]
      linarith [pow_le_pow_left₀ dist_nonneg htri 2,
        hsq2 (dist (empiricalW2 (0 : H) x) diracO) (dist diracO (sys.μ s))]
    refine ⟨?_, ?_⟩
    · exact ((integrable_map_measure hm_w2.aestronglyMeasurable
        (fam.hXbar_meas n s).aemeasurable).mp (hlaw ▸ hPμ_int))
    · have him := integral_map (μ := fam.P n) (φ := fam.Xbar n s)
        (fam.hXbar_meas n s).aemeasurable hm_w2.aestronglyMeasurable
      rw [hlaw] at him
      rw [show (∫ ω : fam.Ω n, efn n s ω ∂fam.P n) =
          ∫ x : Fin (n + 1) → H, dist (empiricalW2 (0 : H) x) (sys.μ s) ^ 2 ∂Pμ from him.symm]
      exact uniform_empirical_w2_sq_le (sys.μ s) (sys.hμ_mom s hs)
  have he_prod_int (n : ℕ) :
      Integrable (Function.uncurry (efn n)) (μI.prod (fam.P n)) := by
    have h1f : AEStronglyMeasurable (Function.uncurry (efn n)) (μI.prod (fam.P n)) :=
      (he_joint_meas n).aestronglyMeasurable
    rw [integrable_prod_iff h1f]
    refine ⟨?_, ?_⟩
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_
      exact (he_exp_bound n s ⟨hs.1.le, hs.2⟩).1
    · refine (integrable_const (4 * sys.M2)).mono' h1f.norm.integral_prod_right' ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_
      have hb := (he_exp_bound n s ⟨hs.1.le, hs.2⟩).2
      have heq : (∫ x : fam.Ω n, ‖Function.uncurry (efn n) (s, x)‖ ∂fam.P n) =
          ∫ ω : fam.Ω n, efn n s ω ∂fam.P n :=
        integral_congr_ae (.of_forall fun ω ↦ Real.norm_of_nonneg (sq_nonneg _))
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), heq]
      exact hb
  have : Nonempty (Set.Icc 0 sys.T) := ⟨⟨0, Set.left_mem_Icc.mpr sys.hT⟩⟩
  obtain ⟨denseT, hdT⟩ := TopologicalSpace.exists_dense_seq (Set.Icc 0 sys.T)
  let supExpr (n : ℕ) (ω : fam.Ω n) : ℝ :=
    sSup ((fun t ↦ φfn n t ω) '' Set.Icc 0 sys.T)
  have hsup_eq_iSup (n : ℕ) (ω : fam.Ω n) :
      supExpr n ω = ⨆ k : ℕ, φfn n (denseT k) ω := by
    have hcont : Continuous (fun t ↦ φfn n t ω) :=
      continuous_const.mul (continuous_finsetSum _ fun i _ ↦
        (((continuous_apply i).comp (fam.hX_cont n ω)).sub
          ((continuous_apply i).comp (fam.hXbar_cont n ω))).norm.pow 2)
    exact sSup_image_Icc_eq_ciSup sys.hT hcont.continuousOn denseT hdT
  have hsup_meas (n : ℕ) : Measurable (supExpr n) := by
    have hfn_eq : supExpr n = fun ω ↦ ⨆ k : ℕ, φfn n (denseT k) ω := funext (hsup_eq_iSup n)
    rw [hfn_eq]
    exact Measurable.iSup fun k ↦ hφ_meas n (denseT k)
  have hswap (n : ℕ) :
      (∫ ω : fam.Ω n, (∫ s in (0 : ℝ)..sys.T, efn n s ω) ∂(fam.P n)) =
        ∫ s in (0 : ℝ)..sys.T, (∫ ω : fam.Ω n, efn n s ω ∂(fam.P n)) := by
    have hp := he_prod_int n
    dsimp only [μI] at hp
    rw [← Set.uIoc_of_le sys.hT] at hp
    exact (intervalIntegral_integral_swap hp).symm
  have hint_path (n : ℕ) :
      Integrable (fun ω : fam.Ω n ↦ ∫ s in (0 : ℝ)..sys.T, efn n s ω) (fam.P n) := by
    have hp := he_prod_int n
    have hi := hp.integral_prod_right
    simpa only [μI, intervalIntegral.integral_of_le sys.hT, Function.uncurry_apply_pair] using hi
  have hsup_int (n : ℕ) : Integrable (supExpr n) (fam.P n) := by
    refine ((hint_path n).const_mul Cexp).mono' (hsup_meas n).aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    have hnn : 0 ≤ supExpr n ω := by
      calc (0 : ℝ) ≤ φfn n 0 ω := by positivity
        _ ≤ supExpr n ω := le_csSup ((isCompact_Icc.image_of_continuousOn
            ((continuous_const.mul (continuous_finsetSum _ fun i _ ↦
              (((continuous_apply i).comp (fam.hX_cont n ω)).sub
                ((continuous_apply i).comp (fam.hXbar_cont n ω))).norm.pow
              2)).continuousOn)).bddAbove)
            (Set.mem_image_of_mem (fun t ↦ φfn n t ω) (Set.left_mem_Icc.mpr sys.hT))
    rw [Real.norm_of_nonneg hnn]
    exact hpath n ω
  have hE_le (n : ℕ) :
      (∫ ω : fam.Ω n, supExpr n ω ∂(fam.P n)) ≤
        Cexp * ∫ s in (0 : ℝ)..sys.T, (∫ ω : fam.Ω n, efn n s ω ∂(fam.P n)) := by
    calc (∫ ω : fam.Ω n, supExpr n ω ∂(fam.P n))
        ≤ ∫ ω : fam.Ω n, Cexp * (∫ s in (0 : ℝ)..sys.T, efn n s ω) ∂(fam.P n) :=
          integral_mono (hsup_int n) ((hint_path n).const_mul Cexp) (hpath n)
      _ = Cexp * ∫ ω : fam.Ω n, (∫ s in (0 : ℝ)..sys.T, efn n s ω) ∂(fam.P n) :=
          integral_const_mul _ _
      _ = Cexp * ∫ s in (0 : ℝ)..sys.T, (∫ ω : fam.Ω n, efn n s ω ∂(fam.P n)) := by
          rw [hswap n]
  have hF_tendsto :
      Tendsto (fun n : ℕ ↦ ∫ s in (0 : ℝ)..sys.T, (∫ ω : fam.Ω n, efn n s ω ∂(fam.P n)))
        atTop (𝓝 0) := by
    simp_rw [intervalIntegral.integral_of_le sys.hT]
    have hlim : ∀ᵐ s ∂μI, Tendsto (fun n : ℕ ↦ ∫ ω : fam.Ω n, efn n s ω ∂(fam.P n))
        atTop (𝓝 0) := by
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_
      have hsI : s ∈ Set.Icc 0 sys.T := ⟨hs.1.le, hs.2⟩
      have hlaw (n : ℕ) : (fam.P n).map (fam.Xbar n s) =
          Measure.pi fun _ : Fin (n + 1) ↦ ((sys.μ s).toProbabilityMeasure : Measure H) :=
        fam.hXbar_law n s hsI
      have heq (n : ℕ) : (∫ ω : fam.Ω n, efn n s ω ∂(fam.P n)) =
          ∫ x : Fin (n + 1) → H, dist (empiricalW2 (0 : H) x) (sys.μ s) ^ 2
            ∂Measure.pi fun _ : Fin (n + 1) ↦ ((sys.μ s).toProbabilityMeasure : Measure H) := by
        have him := integral_map (μ := fam.P n) (φ := fam.Xbar n s)
          (fam.hXbar_meas n s).aemeasurable
          ((measurable_empiricalW2_dist (0 : H) (sys.μ s)).pow_const 2).aestronglyMeasurable
        rw [hlaw n] at him
        exact him.symm
      simp_rw [heq]
      exact empirical_wassersteinTwo_sq_convergence (0 : H) (sys.μ s)
    have hmeas_F (n : ℕ) :
        AEStronglyMeasurable (fun s ↦ ∫ ω : fam.Ω n, efn n s ω ∂(fam.P n)) μI := by
      have hp := he_prod_int n
      exact hp.integral_prod_left.aestronglyMeasurable
    have hbound_F (n : ℕ) :
        ∀ᵐ s ∂μI, ‖∫ ω : fam.Ω n, efn n s ω ∂(fam.P n)‖ ≤ 4 * sys.M2 := by
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs ↦ ?_
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
      exact (he_exp_bound n s ⟨hs.1.le, hs.2⟩).2
    simpa using tendsto_integral_of_dominated_convergence (fun _ ↦ 4 * sys.M2)
      hmeas_F (integrable_const (4 * sys.M2)) hbound_F hlim
  have hRHS_tendsto :
      Tendsto (fun n : ℕ ↦
        Cexp * ∫ s in (0 : ℝ)..sys.T, (∫ ω : fam.Ω n, efn n s ω ∂(fam.P n)))
        atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul hF_tendsto
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hRHS_tendsto
    (fun n ↦ integral_nonneg fun ω ↦ ?_) hE_le
  calc (0 : ℝ) ≤ φfn n 0 ω := by positivity
    _ ≤ supExpr n ω := le_csSup ((isCompact_Icc.image_of_continuousOn
        ((continuous_const.mul (continuous_finsetSum _ fun i _ ↦
          (((continuous_apply i).comp (fam.hX_cont n ω)).sub
            ((continuous_apply i).comp (fam.hXbar_cont n ω))).norm.pow
          2)).continuousOn)).bddAbove)
        (Set.mem_image_of_mem (fun t ↦ φfn n t ω) (Set.left_mem_Icc.mpr sys.hT))

end ContinuousMcKeanVlasov

end OptimizationDynamics.Transport

end
