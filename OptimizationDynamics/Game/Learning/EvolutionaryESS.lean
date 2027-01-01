/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Learning.EvolutionaryDynamics
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OptimizationDynamics.Meta.Provenance

/-!
# Evolutionary Game Dynamics, ESS Stability, and Fisher Ascent

Builds directly on `IsESS` and `symmetricExpectedPayoff` from `EvolutionaryDynamics.lean` to
formalize the core theorems of **Hofbauer–Sigmund (1998)** and **Sandholm (2010)**:

1. **ESS characterization**:
   - `IsStrictSymmetricNash`, `IsStrictSymmetricNash.isESS`: strict symmetric Nash ⇒ ESS.
   - `interior_global_invade_pos`: every interior ESS satisfies `qᵀ A q < p*ᵀ A q` for all
     `q ∈ Δ(ι)` with `q ≠ p*`.
   - `exists_ball_invade_pos`: Maynard Smith–Price local invasion barrier — every ESS `p*` admits
     `δ > 0` such that `qᵀ A q < p*ᵀ A q` for all `q ∈ Δ(ι)` with `0 < ‖q - p*‖ < δ`.
2. **Continuous-time matrix replicator dynamics** (`IsReplicatorOrbit A x`):
   - Simplex invariance (`replicator_sum_eq_one`, `replicator_pos_invariant`) via integrating
     factors `exp(∫ ...)`.
3. **Exact Shahshahani / KL Lyapunov theorem (Hofbauer–Sigmund Thm. 7.2.4)**:
   - `hasDerivAt_kl_replicator`:
     `(d/dt) KL(p* ‖ x(t)) = -(p*ᵀ A x(t) - x(t)ᵀ A x(t))`.
   - `ess_lyapunov_strict_decay`: strict local decrease of `KL(p* ‖ x(t))` near any ESS `p*`.
   - `ess_interior_kl_antitone`: global KL antitonicity for any interior ESS `p*`.
4. **Zero-sum / skew-symmetric Hamiltonian conservation (Rock–Paper–Scissors)**:
   - `skew_replicator_kl_conserved`: when `Aᵀ = -A` and `p*` is an interior Nash equilibrium,
     `KL(p* ‖ x(t)) = KL(p* ‖ x(0))` for all `t ∈ ℝ`.
   - `skew_replicator_not_tendsto`: no non-equilibrium interior orbit converges to `p*`.
5. **Fisher's fundamental theorem of natural selection**:
   - `fisher_natural_selection`: for symmetric `Aᵀ = A`,
     `(d/dt) (x(t)ᵀ A x(t)) = 2 * ∑_i x_i(t) ((A x(t))_i - x(t)ᵀ A x(t))² ≥ 0`.

## References
* Missing keys for integrator: `hofbauer1998`, `sandholm2010`, `maynardsmith1973`.
-/

@[expose] public section

open Finset Filter Topology
open scoped Matrix

namespace OptimizationDynamics.Game.Learning.EvolutionaryESS

variable {ι : Type*} [Fintype ι]

/-! ### Bilinearity helpers for `symmetricExpectedPayoff` -/

private lemma sep_eq_mulVec (A : Matrix ι ι ℝ) (p q : ι → ℝ) :
    symmetricExpectedPayoff A p q = ∑ i : ι, p i * (A.mulVec q) i := by
  simp only [symmetricExpectedPayoff_apply, Matrix.mulVec, dotProduct, mul_sum]
  exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

private lemma sep_add_left (A : Matrix ι ι ℝ) (p r q : ι → ℝ) :
    symmetricExpectedPayoff A (p + r) q =
      symmetricExpectedPayoff A p q + symmetricExpectedPayoff A r q := by
  simp only [sep_eq_mulVec, Pi.add_apply, add_mul, sum_add_distrib]

private lemma sep_smul_left (A : Matrix ι ι ℝ) (c : ℝ) (p q : ι → ℝ) :
    symmetricExpectedPayoff A (c • p) q = c * symmetricExpectedPayoff A p q := by
  simp only [sep_eq_mulVec, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]

private lemma sep_add_right (A : Matrix ι ι ℝ) (p q r : ι → ℝ) :
    symmetricExpectedPayoff A p (q + r) =
      symmetricExpectedPayoff A p q + symmetricExpectedPayoff A p r := by
  simp only [sep_eq_mulVec, Matrix.mulVec_add, Pi.add_apply, mul_add, sum_add_distrib]

private lemma sep_smul_right (A : Matrix ι ι ℝ) (c : ℝ) (p q : ι → ℝ) :
    symmetricExpectedPayoff A p (c • q) = c * symmetricExpectedPayoff A p q := by
  simp only [sep_eq_mulVec, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm,
    ← mul_sum]

private lemma continuous_sep_left (A : Matrix ι ι ℝ) (p : ι → ℝ) :
    Continuous (fun w : ι → ℝ ↦ symmetricExpectedPayoff A w p) := by
  have heq : (fun w : ι → ℝ ↦ symmetricExpectedPayoff A w p) =
      fun w ↦ ∑ i : ι, w i * (A.mulVec p) i := funext fun w ↦ sep_eq_mulVec A w p
  rw [heq]; exact continuous_finsetSum univ fun i _ ↦ (continuous_apply i).mul continuous_const

private lemma continuous_sep_quad (A : Matrix ι ι ℝ) :
    Continuous (fun w : ι → ℝ ↦ symmetricExpectedPayoff A w w) := by
  have heq : (fun w : ι → ℝ ↦ symmetricExpectedPayoff A w w) =
      fun w ↦ ∑ i : ι, w i * ∑ j : ι, A i j * w j := funext fun w ↦ sep_eq_mulVec A w w
  rw [heq]
  exact continuous_finsetSum univ fun i _ ↦
    (continuous_apply i).mul (continuous_finsetSum univ fun j _ ↦
      continuous_const.mul (continuous_apply j))

/-! ### Part 1: Strict Nash and ESS invasion-barrier characterizations -/

/-- A strategy `p* ∈ Δ(ι)` is a **strict symmetric Nash equilibrium** if `qᵀ A p* < p*ᵀ A p*` for
every `q ∈ Δ(ι)` with `q ≠ p*`. -/
def IsStrictSymmetricNash (A : Matrix ι ι ℝ) (p : ι → ℝ) : Prop :=
  p ∈ simplex ι ∧ ∀ q ∈ simplex ι, q ≠ p →
    symmetricExpectedPayoff A q p < symmetricExpectedPayoff A p p

/-- Every strict symmetric Nash equilibrium is an ESS. -/
theorem IsStrictSymmetricNash.isESS {A : Matrix ι ι ℝ} {p : ι → ℝ}
    (hp : IsStrictSymmetricNash A p) : IsESS A p :=
  ⟨hp.1, fun q hq hne ↦ ⟨(hp.2 q hq hne).le, fun heq ↦ absurd heq (hp.2 q hq hne).ne⟩⟩

/-- **Global strict invasion inequality for interior ESS**: if `p*` is an ESS with `∀ i, 0 < p* i`,
then `qᵀ A q < p*ᵀ A q` for **every** `q ∈ Δ(ι)` with `q ≠ p*`! -/
@[main_result, folklore]
theorem interior_global_invade_pos {A : Matrix ι ι ℝ} {p : ι → ℝ}
    (hp : IsESS A p) (hp_pos : ∀ i, 0 < p i)
    {q : ι → ℝ} (hq : q ∈ simplex ι) (hne : q ≠ p) :
    symmetricExpectedPayoff A q q < symmetricExpectedPayoff A p q := by
  have heq : symmetricExpectedPayoff A q p = symmetricExpectedPayoff A p p := by
    have hle : ∀ i : ι, (A.mulVec p) i ≤ symmetricExpectedPayoff A p p := fun i ↦ by
      classical
      have hsi : (Pi.single i (1 : ℝ) : ι → ℝ) ∈ simplex ι :=
        ⟨fun j ↦ by by_cases h : j = i <;> simp [h], by simp⟩
      have h1 : symmetricExpectedPayoff A (Pi.single i 1) p ≤ symmetricExpectedPayoff A p p := by
        by_cases he : (Pi.single i (1 : ℝ) : ι → ℝ) = p
        · rw [he]
        · exact (hp.2 _ hsi he).1
      simpa [sep_eq_mulVec, Pi.single_apply] using h1
    have hall : ∀ i : ι, (A.mulVec p) i = symmetricExpectedPayoff A p p := fun i ↦ by
      by_contra hne_i
      have hlt : (A.mulVec p) i < symmetricExpectedPayoff A p p := lt_of_le_of_ne (hle i) hne_i
      have hsum : ∑ j : ι, p j * (A.mulVec p) j <
          ∑ j : ι, p j * symmetricExpectedPayoff A p p :=
        sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_left (hle j) (hp.1.1 j))
          ⟨i, mem_univ i, mul_lt_mul_of_pos_left hlt (hp_pos i)⟩
      rw [← sum_mul, hp.1.2, one_mul, ← sep_eq_mulVec] at hsum
      exact lt_irrefl _ hsum
    rw [sep_eq_mulVec]
    simp only [hall, ← sum_mul, hq.2, one_mul]
  exact (hp.2 q hq hne).2 heq

/-- **Maynard Smith–Price local invasion barrier** (Hofbauer–Sigmund Thm. 6.4.1):
every ESS `p*` on a finite strategy set admits `δ > 0` such that `qᵀ A q < p*ᵀ A q` for all
`q ∈ Δ(ι)` with `0 < ‖q - p*‖ < δ`. -/
@[main_result, folklore, nolint unusedArguments]
theorem exists_ball_invade_pos [Nonempty ι] {A : Matrix ι ι ℝ} {p : ι → ℝ}
    (hp : IsESS A p) :
    ∃ δ > 0, ∀ q ∈ simplex ι, q ≠ p → ‖q - p‖ < δ →
      symmetricExpectedPayoff A q q < symmetricExpectedPayoff A p q := by
  classical
  by_contra hall
  push Not at hall
  have hseq : ∀ n : ℕ, ∃ q ∈ simplex ι, q ≠ p ∧ ‖q - p‖ < ((n : ℝ) + 1)⁻¹ ∧
      symmetricExpectedPayoff A p q ≤ symmetricExpectedPayoff A q q := fun n ↦
    hall ((n : ℝ) + 1)⁻¹ (by positivity)
  choose q hq_mem hq_ne hq_norm hq_ge using hseq
  let d : ℕ → ι → ℝ := fun n ↦ (‖q n - p‖⁻¹) • (q n - p)
  have hd_norm : ∀ n : ℕ, ‖d n‖ = 1 := fun n ↦ by
    have hn_pos : 0 < ‖q n - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hq_ne n))
    rw [show d n = (‖q n - p‖⁻¹) • (q n - p) from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hn_pos), inv_mul_cancel₀ hn_pos.ne']
  have hcomp_sph : IsCompact (Metric.sphere (0 : ι → ℝ) 1) := isCompact_sphere (0 : ι → ℝ) 1
  obtain ⟨v, hv_sph, φ, hφ_mono, hφ_lim⟩ :=
    hcomp_sph.tendsto_subseq fun n ↦ by
      rw [Metric.mem_sphere, dist_zero_right]; exact hd_norm n
  have hv_norm : ‖v‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hv_sph
  have hv_ne : v ≠ 0 := fun h ↦ by simp [h] at hv_norm
  have hsum_v : ∑ i : ι, v i = 0 := by
    have hsum_d : ∀ n : ℕ, ∑ i : ι, d n i = 0 := fun n ↦ by
      simp only [d, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, ← mul_sum, sum_sub_distrib,
        (hq_mem n).2, hp.1.2, sub_self, mul_zero]
    have hlim : Tendsto (fun n ↦ ∑ i : ι, d (φ n) i) atTop (𝓝 (∑ i : ι, v i)) :=
      tendsto_finsetSum univ fun i _ ↦ (continuous_apply i).continuousAt.tendsto.comp hφ_lim
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n ↦ (hsum_d (φ n)).symm)
  have hv_nn : ∀ i : ι, p i = 0 → 0 ≤ v i := fun i hpi ↦ by
    have hd_nn : ∀ n : ℕ, 0 ≤ d (φ n) i := fun n ↦ by
      dsimp [d]; rw [hpi, sub_zero]
      exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) ((hq_mem (φ n)).1 i)
    exact ge_of_tendsto ((continuous_apply i).continuousAt.tendsto.comp hφ_lim)
      (Eventually.of_forall hd_nn)
  have hε_ex : ∃ ε : ℝ, 0 < ε ∧ p + ε • v ∈ simplex ι := by
    let posSupp : Finset ι := univ.filter fun i ↦ 0 < p i
    have hne_s : posSupp.Nonempty := by
      by_contra hem; rw [not_nonempty_iff_eq_empty] at hem
      have hz : ∑ i : ι, p i = 0 := sum_eq_zero fun i _ ↦
        le_antisymm (not_lt.mp fun hpos ↦ by
          have : i ∈ posSupp := mem_filter.mpr ⟨mem_univ i, hpos⟩
          rw [hem] at this; exact notMem_empty i this) (hp.1.1 i)
      linarith [hp.1.2]
    let minp : ℝ := posSupp.inf' hne_s p
    have hminp : 0 < minp := (lt_inf'_iff hne_s).mpr fun i hi ↦ (mem_filter.mp hi).2
    refine ⟨minp, hminp, ⟨fun i ↦ ?_, ?_⟩⟩
    · change 0 ≤ p i + minp * v i
      by_cases hpi : 0 < p i
      · have hle_p : minp ≤ p i := inf'_le p (mem_filter.mpr ⟨mem_univ i, hpi⟩)
        have hvi : -1 ≤ v i := (abs_le.mp (by
          have := norm_le_pi_norm v i
          rwa [Real.norm_eq_abs, hv_norm] at this)).1
        nlinarith
      · have hp0 : p i = 0 := le_antisymm (not_lt.mp hpi) (hp.1.1 i)
        rw [hp0, zero_add]; exact mul_nonneg hminp.le (hv_nn i hp0)
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, sum_add_distrib, ← mul_sum,
        hp.1.2, hsum_v, mul_zero, add_zero]
  obtain ⟨ε, hε, hr_mem⟩ := hε_ex
  let r : ι → ℝ := p + ε • v
  have hr_ne : r ≠ p := fun heq ↦ by
    have : ε • v = 0 := by simpa [r] using congrArg (· - p) heq
    exact hv_ne ((smul_eq_zero.mp this).resolve_left hε.ne')
  have hq_eq : ∀ n : ℕ, q (φ n) = p + ‖q (φ n) - p‖ • d (φ n) := fun n ↦ by
    have hn_pos : 0 < ‖q (φ n) - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hq_ne (φ n)))
    funext i; dsimp [d]; field_simp [hn_pos.ne']; ring
  have hdiff_id : ∀ (t : ℝ) (w : ι → ℝ),
      symmetricExpectedPayoff A (p + t • w) (p + t • w) -
      symmetricExpectedPayoff A p (p + t • w) =
      t * (symmetricExpectedPayoff A w p + t * symmetricExpectedPayoff A w w) := fun t w ↦ by
    simp only [sep_add_left, sep_smul_left, sep_add_right, sep_smul_right]; ring
  have hv_le : symmetricExpectedPayoff A v p ≤ 0 := by
    have hr := (hp.2 r hr_mem hr_ne).1
    have hsub : symmetricExpectedPayoff A r p - symmetricExpectedPayoff A p p =
        ε * symmetricExpectedPayoff A v p := by
      simp only [r, sep_add_left, sep_smul_left]; ring
    exact nonpos_of_mul_nonpos_right (by linarith) hε
  have hv_ge : 0 ≤ symmetricExpectedPayoff A v p := by
    have hlim_t : Tendsto (fun n ↦ ‖q (φ n) - p‖) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ (hq_norm (φ n)).le)
        ((tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1
          tendsto_natCast_atTop_atTop)).comp hφ_mono.tendsto_atTop)
    have hlim_lhs : Tendsto (fun n ↦ symmetricExpectedPayoff A (d (φ n)) p +
        ‖q (φ n) - p‖ * symmetricExpectedPayoff A (d (φ n)) (d (φ n))) atTop
        (𝓝 (symmetricExpectedPayoff A v p)) := by
      simpa using ((continuous_sep_left A p).continuousAt.tendsto.comp hφ_lim).add
        (hlim_t.mul ((continuous_sep_quad A).continuousAt.tendsto.comp hφ_lim))
    have hnn : ∀ n : ℕ, 0 ≤ symmetricExpectedPayoff A (d (φ n)) p +
        ‖q (φ n) - p‖ * symmetricExpectedPayoff A (d (φ n)) (d (φ n)) := fun n ↦ by
      have ht_pos : 0 < ‖q (φ n) - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hq_ne (φ n)))
      have hg := hq_ge (φ n)
      rw [hq_eq n] at hg
      exact nonneg_of_mul_nonneg_right (by linarith [hdiff_id ‖q (φ n) - p‖ (d (φ n))]) ht_pos
    exact ge_of_tendsto hlim_lhs (Eventually.of_forall hnn)
  have hv_eq0 : symmetricExpectedPayoff A v p = 0 := le_antisymm hv_le hv_ge
  have hr_eq : symmetricExpectedPayoff A r p = symmetricExpectedPayoff A p p := by
    simp only [r, sep_add_left, sep_smul_left, hv_eq0, mul_zero, add_zero]
  have hv_neg : symmetricExpectedPayoff A v v < 0 := by
    have hlt := (hp.2 r hr_mem hr_ne).2 hr_eq
    have hsub := hdiff_id ε v
    change symmetricExpectedPayoff A r r - symmetricExpectedPayoff A p r =
      ε * (symmetricExpectedPayoff A v p + ε * symmetricExpectedPayoff A v v) at hsub
    rw [hv_eq0, zero_add] at hsub
    have h1 : ε * (ε * symmetricExpectedPayoff A v v) < 0 := by linarith
    have h2 : ε * symmetricExpectedPayoff A v v < 0 := neg_of_mul_neg_right h1 hε.le
    exact neg_of_mul_neg_right h2 hε.le
  have hd_le0 : ∀ n : ℕ, symmetricExpectedPayoff A (d (φ n)) p ≤ 0 := fun n ↦ by
    have ht_pos : 0 < ‖q (φ n) - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hq_ne (φ n)))
    have h1 := (hp.2 (q (φ n)) (hq_mem (φ n)) (hq_ne (φ n))).1
    rw [hq_eq n] at h1
    simp only [sep_add_left, sep_smul_left] at h1
    exact nonpos_of_mul_nonpos_right (by linarith) ht_pos
  have hd_nn : ∀ n : ℕ, 0 ≤ symmetricExpectedPayoff A (d (φ n)) (d (φ n)) := fun n ↦ by
    have ht_pos : 0 < ‖q (φ n) - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hq_ne (φ n)))
    have hg := hq_ge (φ n)
    rw [hq_eq n] at hg
    have h1 : 0 ≤ symmetricExpectedPayoff A (d (φ n)) p +
        ‖q (φ n) - p‖ * symmetricExpectedPayoff A (d (φ n)) (d (φ n)) :=
      nonneg_of_mul_nonneg_right (by linarith [hdiff_id ‖q (φ n) - p‖ (d (φ n))]) ht_pos
    exact nonneg_of_mul_nonneg_right (by linarith [hd_le0 n]) ht_pos
  have hv_ge0 : 0 ≤ symmetricExpectedPayoff A v v :=
    ge_of_tendsto ((continuous_sep_quad A).continuousAt.tendsto.comp hφ_lim)
      (Eventually.of_forall hd_nn)
  linarith

/-! ### Part 2: Continuous-time replicator dynamics and simplex invariance -/

/-- A differentiable curve `x : ℝ → ι → ℝ` solves the **continuous-time matrix replicator ODE**
`ẋ_i(t) = x_i(t) * ((A x(t))_i - x(t)ᵀ A x(t))`. -/
def IsReplicatorOrbit (A : Matrix ι ι ℝ) (x : ℝ → ι → ℝ) : Prop :=
  ∀ (t : ℝ) (i : ι),
    HasDerivAt (fun s ↦ x s i)
      (x t i * ((A.mulVec (x t)) i - symmetricExpectedPayoff A (x t) (x t))) t

/-- Total mass conservation along replicator orbits starting on the hyperplane `∑_i x_i = 1`. -/
theorem replicator_sum_eq_one {A : Matrix ι ι ℝ} {x : ℝ → ι → ℝ}
    (hx : IsReplicatorOrbit A x) (hsum0 : ∑ i : ι, x 0 i = 1) :
    ∀ t : ℝ, ∑ i : ι, x t i = 1 := by
  let g : ℝ → ℝ := fun t ↦ (∑ i : ι, x t i) - 1
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (-symmetricExpectedPayoff A (x t) (x t) * g t) t :=
    fun t ↦ by
      have hd := (HasDerivAt.fun_sum fun i (_ : i ∈ univ) ↦ hx t i).sub_const 1
      have heq : ∑ i : ι, x t i * ((A.mulVec (x t)) i - symmetricExpectedPayoff A (x t) (x t)) =
          -symmetricExpectedPayoff A (x t) (x t) * g t := by
        simp only [mul_sub, sum_sub_distrib, ← sum_mul, ← sep_eq_mulVec, g]; ring
      rwa [heq] at hd
  have hcont_x : Continuous x := continuous_pi fun i ↦
    continuous_iff_continuousAt.mpr fun t ↦ (hx t i).continuousAt
  have hcont : Continuous (fun t ↦ symmetricExpectedPayoff A (x t) (x t)) :=
    (continuous_sep_quad A).comp hcont_x
  intro t
  let H : ℝ → ℝ := fun s ↦ ∫ u in (0 : ℝ)..s, symmetricExpectedPayoff A (x u) (x u)
  have hH : ∀ s : ℝ, HasDerivAt H (symmetricExpectedPayoff A (x s) (x s)) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 s)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have hprod : ∀ s : ℝ, HasDerivAt (fun u ↦ Real.exp (H u) * g u) 0 s := fun s ↦ by
    have hd := (hH s).exp.mul (hg_deriv s)
    convert hd using 1; ring
  have hconst : Real.exp (H t) * g t = Real.exp (H 0) * g 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hprod s).differentiableAt) (fun s ↦ (hprod s).deriv) t 0
  have hg0 : g 0 = 0 := by simp [g, hsum0]
  rw [hg0, mul_zero] at hconst
  have : g t = 0 := (mul_eq_zero.mp hconst).resolve_left (Real.exp_pos _).ne'
  linarith [show g t = (∑ i : ι, x t i) - 1 from rfl]

/-- **Positivity invariance** of every coordinate under continuous-time replicator dynamics:
if `x_i(0) > 0`, then `x_i(t) > 0` for all `t ∈ ℝ`! -/
theorem replicator_pos_invariant {A : Matrix ι ι ℝ} {x : ℝ → ι → ℝ}
    (hx : IsReplicatorOrbit A x) {i : ι} (hi0 : 0 < x 0 i) :
    ∀ t : ℝ, 0 < x t i := by
  have hcont_x : Continuous x := continuous_pi fun j ↦
    continuous_iff_continuousAt.mpr fun t ↦ (hx t j).continuousAt
  have hcont : Continuous (fun t ↦ (A.mulVec (x t)) i - symmetricExpectedPayoff A (x t) (x t)) :=
    (continuous_finsetSum univ fun j _ ↦
      continuous_const.mul ((continuous_apply j).comp hcont_x)).sub
      ((continuous_sep_quad A).comp hcont_x)
  let H : ℝ → ℝ := fun s ↦
    ∫ u in (0 : ℝ)..s, ((A.mulVec (x u)) i - symmetricExpectedPayoff A (x u) (x u))
  have hH : ∀ s : ℝ, HasDerivAt H
      ((A.mulVec (x s)) i - symmetricExpectedPayoff A (x s) (x s)) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hcont.intervalIntegrable 0 s)
      (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
  have hprod : ∀ s : ℝ, HasDerivAt (fun u ↦ Real.exp (-H u) * x u i) 0 s := fun s ↦ by
    have hd := (hH s).neg.exp.mul (hx s i)
    convert hd using 1; ring
  intro t
  have hconst : Real.exp (-H t) * x t i = Real.exp (-H 0) * x 0 i :=
    is_const_of_deriv_eq_zero (fun s ↦ (hprod s).differentiableAt) (fun s ↦ (hprod s).deriv) t 0
  have hxt : x t i = Real.exp (H t) * x 0 i := by
    have hH0 : H 0 = 0 := intervalIntegral.integral_same
    rw [hH0, neg_zero, Real.exp_zero, one_mul] at hconst
    calc x t i = Real.exp (H t) * (Real.exp (-H t) * x t i) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ = Real.exp (H t) * x 0 i := by rw [hconst]
  rw [hxt]; exact mul_pos (Real.exp_pos _) hi0

/-! ### Part 3: Exact Shahshahani / KL Lyapunov theorem (Hofbauer–Sigmund Thm. 7.2.4) -/

/-- The **Shahshahani / KL Lyapunov function** `V_{p*}(x) = ∑_i p*_i log(p*_i / x_i)`. -/
noncomputable def klLyapunov (p x : ι → ℝ) : ℝ :=
  ∑ i : ι, p i * Real.log (p i / x i)

theorem klLyapunov_nonneg {p x : ι → ℝ} (hp : p ∈ simplex ι) (hx : x ∈ simplex ι)
    (hx_pos : ∀ i, 0 < x i) : 0 ≤ klLyapunov p x := by
  have hterm : ∀ i : ι, p i - x i ≤ p i * Real.log (p i / x i) := fun i ↦ by
    by_cases hpi : p i = 0
    · simp only [hpi, zero_sub, zero_div, Real.log_zero, mul_zero]; linarith [hx_pos i]
    · have hpi_pos : 0 < p i := lt_of_le_of_ne (hp.1 i) (Ne.symm hpi)
      have hlog := Real.log_le_sub_one_of_pos (div_pos (hx_pos i) hpi_pos)
      rw [Real.log_div (hx_pos i).ne' hpi_pos.ne'] at hlog
      have hneg : 1 - x i / p i ≤ Real.log (p i / x i) := by
        rw [Real.log_div hpi_pos.ne' (hx_pos i).ne']; linarith
      have hm := mul_le_mul_of_nonneg_left hneg hpi_pos.le
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hpi_pos.ne'] at hm
      exact hm
  have hsum := sum_le_sum (s := univ) fun i _ ↦ hterm i
  simp only [sum_sub_distrib, hp.2, hx.2, sub_self] at hsum
  exact hsum

/-- **Exact Shahshahani / KL derivative identity (Hofbauer–Sigmund Thm. 7.2.4)**:
along every positive replicator orbit `x(t)`,
`(d/dt) KL(p* ‖ x(t)) = -(p*ᵀ A x(t) - x(t)ᵀ A x(t))`! -/
@[main_result, folklore]
theorem hasDerivAt_kl_replicator {A : Matrix ι ι ℝ} {p : ι → ℝ} (hp : p ∈ simplex ι)
    {x : ℝ → ι → ℝ} (hx : IsReplicatorOrbit A x) {t : ℝ} (hx_pos : ∀ i, 0 < x t i) :
    HasDerivAt (fun s ↦ klLyapunov p (x s))
      (-(symmetricExpectedPayoff A p (x t) - symmetricExpectedPayoff A (x t) (x t))) t := by
  have hterm : ∀ i : ι,
      HasDerivAt (fun s ↦ p i * Real.log (p i / x s i))
        (-(p i * ((A.mulVec (x t)) i - symmetricExpectedPayoff A (x t) (x t)))) t := fun i ↦ by
    by_cases hpi : p i = 0
    · simp only [hpi, zero_mul, neg_zero]
      exact hasDerivAt_const t 0
    · have hpi_pos : 0 < p i := lt_of_le_of_ne (hp.1 i) (Ne.symm hpi)
      have hlog_eq : ∀ᶠ s in 𝓝 t, p i * Real.log (p i / x s i) =
          p i * (Real.log (p i) - Real.log (x s i)) := by
        filter_upwards [(hx t i).continuousAt.eventually (lt_mem_nhds (hx_pos i))] with s hs
        rw [Real.log_div hpi_pos.ne' hs.ne']
      have hd : HasDerivAt (fun s ↦ p i * (Real.log (p i) - Real.log (x s i)))
          (-(p i * ((A.mulVec (x t)) i - symmetricExpectedPayoff A (x t) (x t)))) t := by
        have h1 := ((hasDerivAt_const t (Real.log (p i))).sub
          ((hx t i).log (hx_pos i).ne')).const_mul (p i)
        convert h1 using 1
        field_simp [(hx_pos i).ne']; ring
      exact hd.congr_of_eventuallyEq hlog_eq
  have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ univ) ↦ hterm i
  have hval : ∑ i : ι, -(p i * ((A.mulVec (x t)) i - symmetricExpectedPayoff A (x t) (x t))) =
      -(symmetricExpectedPayoff A p (x t) - symmetricExpectedPayoff A (x t) (x t)) := by
    rw [sep_eq_mulVec, sep_eq_mulVec]
    simp only [sum_neg_distrib, mul_sub, sum_sub_distrib, ← sum_mul, hp.2, one_mul]
  rwa [hval] at hsum

/-- **Strict KL Lyapunov decay for ESS**: for every ESS `p*`, there exists `δ > 0` such that
`(d/dt) KL(p* ‖ x(t)) < 0` at every positive replicator state `x(t) ∈ Δ(ι) \ {p*}` with
`‖x(t) - p*‖ < δ`. -/
@[main_result, folklore]
theorem ess_lyapunov_strict_decay [Nonempty ι] {A : Matrix ι ι ℝ} {p : ι → ℝ} (hp : IsESS A p) :
    ∃ δ > 0, ∀ (x : ℝ → ι → ℝ) (_ : IsReplicatorOrbit A x) (t : ℝ),
      x t ∈ simplex ι → (∀ i, 0 < x t i) → x t ≠ p → ‖x t - p‖ < δ →
      ∃ d : ℝ, HasDerivAt (fun s ↦ klLyapunov p (x s)) d t ∧ d < 0 := by
  obtain ⟨δ, hδ, hinv⟩ := exists_ball_invade_pos hp
  refine ⟨δ, hδ, fun x hx t hmem hpos hne hnorm ↦ ?_⟩
  exact ⟨-(symmetricExpectedPayoff A p (x t) - symmetricExpectedPayoff A (x t) (x t)),
    hasDerivAt_kl_replicator hp.1 hx hpos,
    by linarith [hinv (x t) hmem hne hnorm]⟩

/-- **Global KL Lyapunov monotonicity for any interior ESS**: along every positive replicator orbit
`x(t)` starting in `int Δ(ι)`, `t ↦ KL(p* ‖ x(t))` is antitone on `ℝ`. -/
@[main_result, folklore]
theorem ess_interior_kl_antitone {A : Matrix ι ι ℝ} {p : ι → ℝ}
    (hp : IsESS A p) (hp_pos : ∀ i, 0 < p i)
    {x : ℝ → ι → ℝ} (hx : IsReplicatorOrbit A x)
    (hx0_mem : x 0 ∈ simplex ι) (hx0_pos : ∀ i, 0 < x 0 i) :
    Antitone (fun t ↦ klLyapunov p (x t)) := by
  refine antitone_of_deriv_nonpos
    (fun t ↦ (hasDerivAt_kl_replicator hp.1 hx
      (fun i ↦ replicator_pos_invariant hx (hx0_pos i) t)).differentiableAt)
    fun t ↦ ?_
  have hpos : ∀ i, 0 < x t i := fun i ↦ replicator_pos_invariant hx (hx0_pos i) t
  have hmem : x t ∈ simplex ι := ⟨fun i ↦ (hpos i).le, replicator_sum_eq_one hx hx0_mem.2 t⟩
  rw [(hasDerivAt_kl_replicator hp.1 hx hpos).deriv]
  by_cases heq : x t = p
  · rw [heq, sub_self, neg_zero]
  · linarith [interior_global_invade_pos hp hp_pos hmem heq]

/-! ### Part 4: Zero-sum / skew-symmetric conservation & non-convergence (RPS) -/

/-- **Zero-sum Hamiltonian conservation (Hofbauer–Sigmund §7.5)**:
for any skew-symmetric payoff matrix `Aᵀ = -A` and any interior symmetric Nash equilibrium `p*`,
the KL divergence `KL(p* ‖ x(t))` is an **exact conserved quantity** along every positive
replicator orbit `x(t)`! -/
@[main_result, folklore]
theorem skew_replicator_kl_conserved {A : Matrix ι ι ℝ} (hskew : Aᵀ = -A)
    {p : ι → ℝ} (hp : p ∈ simplex ι)
    (hnash : ∀ i : ι, (A.mulVec p) i = 0)
    {x : ℝ → ι → ℝ} (hx : IsReplicatorOrbit A x)
    (hx0_pos : ∀ i, 0 < x 0 i) :
    ∀ t : ℝ, klLyapunov p (x t) = klLyapunov p (x 0) := by
  have hskew_sep : ∀ u w : ι → ℝ,
      symmetricExpectedPayoff A u w = -symmetricExpectedPayoff A w u := fun u w ↦ by
    simp only [symmetricExpectedPayoff_apply, ← sum_neg_distrib]
    rw [sum_comm]
    refine sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ ?_
    have hij : A i j = -A j i := by
      have := congrArg (fun M : Matrix ι ι ℝ ↦ M j i) hskew
      simpa using this
    rw [hij]; ring
  have hzero_quad : ∀ q : ι → ℝ, symmetricExpectedPayoff A q q = 0 := fun q ↦ by
    linarith [hskew_sep q q]
  have hzero_p : ∀ q : ι → ℝ, symmetricExpectedPayoff A p q = 0 := fun q ↦ by
    have h2 : symmetricExpectedPayoff A q p = 0 := by simp [sep_eq_mulVec, hnash]
    linarith [hskew_sep p q]
  have hderiv0 : ∀ s : ℝ, HasDerivAt (fun u ↦ klLyapunov p (x u)) 0 s := fun s ↦ by
    have hpos : ∀ i, 0 < x s i := fun i ↦ replicator_pos_invariant hx (hx0_pos i) s
    have hd := hasDerivAt_kl_replicator hp hx hpos
    rw [hzero_p (x s), hzero_quad (x s), sub_self, neg_zero] at hd
    exact hd
  intro t
  exact is_const_of_deriv_eq_zero (fun s ↦ (hderiv0 s).differentiableAt)
    (fun s ↦ (hderiv0 s).deriv) t 0

/-- **Uniform boundary repulsion and non-convergence** for skew-symmetric replicator dynamics:
if `x(0) ∈ int Δ(ι)` and `KL(p* ‖ x(0)) > 0`, then `x(t)` never converges to `p*`! -/
@[main_result, folklore]
theorem skew_replicator_not_tendsto {A : Matrix ι ι ℝ} (hskew : Aᵀ = -A)
    {p : ι → ℝ} (hp : p ∈ simplex ι) (hp_pos : ∀ i, 0 < p i)
    (hnash : ∀ i : ι, (A.mulVec p) i = 0)
    {x : ℝ → ι → ℝ} (hx : IsReplicatorOrbit A x)
    (hx0_pos : ∀ i, 0 < x 0 i)
    (hH0 : 0 < klLyapunov p (x 0)) :
    ¬ Tendsto x atTop (𝓝 p) := by
  intro htend
  have hlim : Tendsto (fun t ↦ klLyapunov p (x t)) atTop (𝓝 (klLyapunov p p)) :=
    tendsto_finsetSum univ fun i _ ↦
      ((continuousAt_const.div (continuous_apply i).continuousAt (hp_pos i).ne').log
        (div_pos (hp_pos i) (hp_pos i)).ne').const_mul (p i) |>.tendsto.comp htend
  have hconst := skew_replicator_kl_conserved hskew hp hnash hx hx0_pos
  have heq : klLyapunov p (x 0) = klLyapunov p p :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun t ↦ (hconst t).symm) hlim
  have hzero : klLyapunov p p = 0 :=
    sum_eq_zero fun i _ ↦ by rw [div_self (hp_pos i).ne', Real.log_one, mul_zero]
  linarith

/-! ### Part 5: Fisher's Fundamental Theorem of Natural Selection -/

/-- **Fisher's Fundamental Theorem of Natural Selection** (Hofbauer–Sigmund Thm. 7.8.1):
for any symmetric payoff matrix `Aᵀ = A`, the mean fitness `f(t) = x(t)ᵀ A x(t)` along a
replicator orbit on `Δ(ι)` satisfies `(d/dt) f(t) = 2 * Var_{x(t)}(A x(t)) ≥ 0`! -/
@[main_result, folklore]
theorem fisher_natural_selection {A : Matrix ι ι ℝ} (hsym : Aᵀ = A)
    {x : ℝ → ι → ℝ} (hx : IsReplicatorOrbit A x) (hx0_mem : x 0 ∈ simplex ι)
    (t : ℝ) (hx_nn : ∀ i, 0 ≤ x t i) :
    let avg : ℝ := symmetricExpectedPayoff A (x t) (x t)
    HasDerivAt (fun s ↦ symmetricExpectedPayoff A (x s) (x s))
      (2 * ∑ i : ι, x t i * ((A.mulVec (x t)) i - avg) ^ 2) t ∧
    0 ≤ 2 * ∑ i : ι, x t i * ((A.mulVec (x t)) i - avg) ^ 2 := by
  intro avg
  have hsum1 : ∑ i : ι, x t i = 1 := replicator_sum_eq_one hx hx0_mem.2 t
  have hfn : (fun s ↦ symmetricExpectedPayoff A (x s) (x s)) =
      fun s ↦ ∑ i : ι, x s i * ∑ j : ι, A i j * x s j :=
    funext fun s ↦ sep_eq_mulVec A (x s) (x s)
  have hd : HasDerivAt (fun s ↦ ∑ i : ι, x s i * ∑ j : ι, A i j * x s j)
      (∑ i : ι, ((x t i * ((A.mulVec (x t)) i - avg)) * (∑ j : ι, A i j * x t j) +
        x t i * ∑ j : ι, A i j * (x t j * ((A.mulVec (x t)) j - avg)))) t :=
    HasDerivAt.fun_sum fun i (_ : i ∈ univ) ↦
      (hx t i).mul (HasDerivAt.fun_sum fun j (_ : j ∈ univ) ↦ (hx t j).const_mul (A i j))
  have hval : (∑ i : ι, ((x t i * ((A.mulVec (x t)) i - avg)) * (∑ j : ι, A i j * x t j) +
        x t i * ∑ j : ι, A i j * (x t j * ((A.mulVec (x t)) j - avg)))) =
      2 * ∑ i : ι, x t i * ((A.mulVec (x t)) i - avg) ^ 2 := by
    have hs1 : ∑ i : ι, (x t i * ((A.mulVec (x t)) i - avg)) * (∑ j : ι, A i j * x t j) =
        ∑ i : ι, x t i * ((A.mulVec (x t)) i - avg) * (A.mulVec (x t)) i := rfl
    have hs2 : ∑ i : ι, x t i * ∑ j : ι, A i j * (x t j * ((A.mulVec (x t)) j - avg)) =
        ∑ j : ι, x t j * ((A.mulVec (x t)) j - avg) * (A.mulVec (x t)) j := by
      simp only [mul_sum]; rw [sum_comm]
      refine sum_congr rfl fun j _ ↦ ?_
      have heq : ∀ i : ι, A i j = A j i := fun i ↦ by
        have := congrArg (fun M : Matrix ι ι ℝ ↦ M j i) hsym
        simpa using this
      calc ∑ i : ι, x t i * (A i j * (x t j * ((A.mulVec (x t)) j - avg)))
          = x t j * ((A.mulVec (x t)) j - avg) * ∑ i : ι, A j i * x t i := by
              rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by rw [heq i]; ring
        _ = x t j * ((A.mulVec (x t)) j - avg) * (A.mulVec (x t)) j := rfl
    have hvar : ∑ i : ι, x t i * ((A.mulVec (x t)) i - avg) * (A.mulVec (x t)) i =
        ∑ i : ι, x t i * ((A.mulVec (x t)) i - avg) ^ 2 := by
      have hzero : ∑ i : ι, x t i * ((A.mulVec (x t)) i - avg) * avg = 0 := by
        simp only [← sum_mul, mul_sub, sum_sub_distrib, hsum1, one_mul, ← sep_eq_mulVec]
        change (avg - avg) * avg = 0; ring
      calc ∑ i : ι, x t i * ((A.mulVec (x t)) i - avg) * (A.mulVec (x t)) i
          = (∑ i : ι, x t i * ((A.mulVec (x t)) i - avg) * (A.mulVec (x t)) i) -
            (∑ i : ι, x t i * ((A.mulVec (x t)) i - avg) * avg) := by rw [hzero, sub_zero]
        _ = ∑ i : ι, x t i * ((A.mulVec (x t)) i - avg) ^ 2 := by
            rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ ↦ by ring
    simp only [sum_add_distrib, hs1, hs2, hvar]; ring
  refine ⟨by rw [hfn]; rwa [hval] at hd,
    mul_nonneg (by norm_num) (sum_nonneg fun i _ ↦ mul_nonneg (hx_nn i) (sq_nonneg _))⟩

end OptimizationDynamics.Game.Learning.EvolutionaryESS
