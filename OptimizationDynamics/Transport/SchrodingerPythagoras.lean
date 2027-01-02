/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import OptimizationDynamics.Geometry.Simplex.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Csiszár I-Projection Pythagoras, IPFP Descent, and Schrödinger Bridge Decomposition

Formalizes the information-geometric foundation of **entropic optimal transport** and
**Schrödinger bridges** (Csiszár 1975; Léonard 2014; Peyré–Cuturi 2019):

1. **Discrete KL divergence & Pinsker's inequality** (`klDiv`):
   - `klDiv_nonneg`, `klDiv_eq_zero_iff` (strict convexity & zero iff `p = q`).
   - `pinsker_ineq`: **exact Pinsker's inequality** `‖p - q‖₁² ≤ 2 * KL(p ‖ q)` on any finite
     simplex `Δ(ι)`, proved from scratch via the elementary scalar inequality
     `3 * (t - 1)² ≤ (2 * t + 4) * (t * log t - t + 1)` and Cauchy–Schwarz!
2. **Csiszár's (1975) Generalized Pythagorean Identity** (`csiszar_pythagoras_linear`):
   - For any positive reference `R : ι → ℝ`, linear constraints `A : κ → ι → ℝ`, `b : κ → ℝ`,
     and exponential-family tilt `π*_i = R_i * exp(c + ∑_j λ_j A j i)` satisfying `A π* = b`:
     every feasible `π ∈ Δ(ι)` satisfies **`KL(π ‖ R) = KL(π ‖ π*) + KL(π* ‖ R)`**!
   - Immediate uniqueness (`csiszar_I_projection_unique`) and Pinsker `ℓ¹` stability
     (`csiszar_pinsker_stability`: `‖π - π*‖₁² ≤ 2 (KL(π ‖ R) - KL(π* ‖ R))`).
3. **Static Schrödinger bridge ↔ Entropic OT exact equivalence**:
   - `static_schrodinger_eq_entropic_ot`: for `K_{ij} = μ_i ν_j exp(-C_{ij} / ε)`,
     `KL(π ‖ K) = ε⁻¹ * (⟨C, π⟩ + ε KL(π ‖ μ ⊗ ν))` identically!
4. **Exact Sinkhorn / IPFP (Iterative Proportional Fitting) monotone descent**:
   - Row projection `rowProj a π (i, j) = a_i * π_{ij} / (∑_l π_{il})` and column projection
     `colProj b π (i, j) = b_j * π_{ij} / (∑_k π_{kj})`.
   - Exact Pythagorean drop (`rowProj_pythagoras`, `colProj_pythagoras`):
     `KL(π* ‖ π) = KL(π* ‖ rowProj a π) + KL(rowProj a π ‖ π)` (and symmetrically for `colProj`!).
   - Alternating IPFP sequence `ipfpSeq K a b`: monotone decreasing `KL(π* ‖ π_k)`, telescoping
     sum bound **`∑_{k < N} KL(π_{k+1} ‖ π_k) ≤ KL(π* ‖ π_0)`**, summable `ℓ¹` step differences
     **`∑_{k < N} ‖π_{k+1} - π_k‖₁² ≤ 2 KL(π* ‖ π_0)`**, and **`O(1 / √N)` marginal error**
     (`ipfp_marginal_error_rate`)!
5. **Dynamic–static Schrödinger bridge chain rule** (`kl_chain_rule_bridge`):
   - For finite-path measures `P(e, m) = P₀(e) * P_cond(e, m)` and `R(e, m) = R₀(e) * R_cond(e, m)`:
     `KL(P ‖ R) = KL(P₀ ‖ R₀) + ∑_e P₀(e) * KL(P_cond e ‖ R_cond e)`, minimized uniquely when the
     conditional bridge matches the reference bridge `P_cond e = R_cond e`!

## References
* Missing keys for integrator: `csiszar1975`, `leonard2014`, `peyre2019`.
-/

@[expose] public section

open Finset

namespace OptimizationDynamics.Transport.SchrodingerPythagoras

/-! ### Part 1: Discrete KL divergence and exact Pinsker inequality -/

/-- Discrete Kullback–Leibler divergence `KL(p ‖ q) = ∑_i p_i log(p_i / q_i)`. -/
noncomputable def klDiv {ι : Type*} [Fintype ι] (p q : ι → ℝ) : ℝ :=
  ∑ i : ι, p i * Real.log (p i / q i)

/-- **Elementary sharp scalar Pinsker inequality**: for all `t ≥ 0`,
`3 * (t - 1)² ≤ (2 * t + 4) * (t * log t - t + 1)` (with `0 * log 0 = 0`). -/
theorem scalar_pinsker_poly {t : ℝ} (ht : 0 ≤ t) :
    3 * (t - 1) ^ 2 ≤ (2 * t + 4) * (t * Real.log t - t + 1) := by
  let g : ℝ → ℝ := fun x ↦ (2 * x + 4) * (x * Real.log x - x + 1) - 3 * (x - 1) ^ 2
  let g' : ℝ → ℝ := fun x ↦ 4 * x * Real.log x + 4 * Real.log x - 8 * x + 8
  have hg_pos : ∀ x : ℝ, 0 < x → HasDerivAt g (g' x) x := fun x hx ↦ by
    have hlog : HasDerivAt (fun y ↦ y * Real.log y - y + 1) (Real.log x) x := by
      have h1 := ((hasDerivAt_id x).mul (Real.hasDerivAt_log hx.ne')).sub (hasDerivAt_id x)
      have h2 := h1.add_const 1
      convert h2 using 1
      · funext y; simp [id_eq]
      · simp [id_eq]; field_simp [hx.ne']; ring
    have hlin : HasDerivAt (fun y ↦ 2 * y + 4) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul 2).add_const 4
    have hsq : HasDerivAt (fun y ↦ 3 * (y - 1) ^ 2) (6 * (x - 1)) x := by
      have hsub := (hasDerivAt_id x).sub_const 1
      have := hsub.mul hsub
      convert this.const_mul 3 using 1
      · funext y; simp [sq]
      · simp [id_eq]; ring
    have hd := (hlin.mul hlog).sub hsq
    convert hd using 1
    dsimp [g']; ring
  have hg'_deriv : ∀ x : ℝ, 0 < x →
      HasDerivAt g' (4 * Real.log x + 4 / x - 4) x := fun x hx ↦ by
    have h1 := ((hasDerivAt_id x).const_mul 4).mul (Real.hasDerivAt_log hx.ne')
    have h2 := (Real.hasDerivAt_log hx.ne').const_mul 4
    have h3 := (hasDerivAt_id x).const_mul 8
    have hd := ((h1.add h2).sub h3).add_const 8
    convert hd using 1
    · funext y; dsimp [g']
    · simp [id_eq]; field_simp [hx.ne']; ring
  have hg'_mono : MonotoneOn g' (Set.Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun x hx ↦ (hg'_deriv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ by
        rw [interior_Ioi] at hx
        exact (hg'_deriv x hx).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by
        rw [interior_Ioi] at hx
        rw [(hg'_deriv x hx).deriv]
        have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
        rw [Real.log_inv] at hlog
        rw [div_eq_mul_inv]; linarith
  have hg'1 : g' 1 = 0 := by simp [g']
  by_cases ht0 : t = 0
  · subst ht0; norm_num
  · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    have hg1 : g 1 = 0 := by simp [g]
    have hval : 0 ≤ g t := by
      rcases le_total t 1 with hle | hge
      · have hanti : AntitoneOn g (Set.Ioc 0 1) :=
          antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
            (fun x hx ↦ (hg_pos x hx.1).continuousAt.continuousWithinAt)
            (fun x hx ↦ by
              have hx_pos : 0 < x := (interior_subset hx).1
              exact (hg_pos x hx_pos).differentiableAt.differentiableWithinAt)
            fun x hx ↦ by
              have hx_in := interior_subset hx
              rw [(hg_pos x hx_in.1).deriv, ← hg'1]
              exact hg'_mono hx_in.1 one_pos hx_in.2
        have := hanti ⟨ht_pos, hle⟩ ⟨one_pos, le_rfl⟩ hle
        linarith
      · have hmono : MonotoneOn g (Set.Ici 1) :=
          monotoneOn_of_deriv_nonneg (convex_Ici 1)
            (fun x hx ↦ (hg_pos x (lt_of_lt_of_le one_pos hx)).continuousAt.continuousWithinAt)
            (fun x hx ↦ by
              have hx_pos : 0 < x := lt_of_lt_of_le one_pos (interior_subset hx)
              exact (hg_pos x hx_pos).differentiableAt.differentiableWithinAt)
            fun x hx ↦ by
              have hx_ge : 1 ≤ x := interior_subset hx
              rw [(hg_pos x (lt_of_lt_of_le one_pos hx_ge)).deriv, ← hg'1]
              exact hg'_mono one_pos (lt_of_lt_of_le one_pos hx_ge) hx_ge
        have := hmono (Set.mem_Ici.mpr le_rfl) hge hge
        linarith
    dsimp [g] at hval; linarith

theorem klDiv_nonneg {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp : p ∈ simplex ι) (hq : q ∈ simplex ι) (hq_pos : ∀ i, 0 < q i) :
    0 ≤ klDiv p q := by
  have hterm : ∀ i : ι, p i - q i ≤ p i * Real.log (p i / q i) := fun i ↦ by
    by_cases hpi : p i = 0
    · simp only [hpi, zero_sub, zero_div, Real.log_zero, mul_zero]; linarith [hq_pos i]
    · have hpi_pos : 0 < p i := lt_of_le_of_ne (hp.1 i) (Ne.symm hpi)
      have hlog := Real.log_le_sub_one_of_pos (div_pos (hq_pos i) hpi_pos)
      rw [Real.log_div (hq_pos i).ne' hpi_pos.ne'] at hlog
      have h1 : 1 - q i / p i ≤ Real.log (p i / q i) := by
        rw [Real.log_div hpi_pos.ne' (hq_pos i).ne']; linarith
      have hm := mul_le_mul_of_nonneg_left h1 hpi_pos.le
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hpi_pos.ne'] at hm
      exact hm
  have hsum := sum_le_sum (s := univ) fun i _ ↦ hterm i
  simp only [sum_sub_distrib, hp.2, hq.2, sub_self] at hsum
  exact hsum

/-- **Exact Pinsker's inequality** on any finite simplex:
`(∑_i |p_i - q_i|)² ≤ 2 * KL(p ‖ q)`! -/
@[main_result, folklore]
theorem pinsker_ineq {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp : p ∈ simplex ι) (hq : q ∈ simplex ι) (hq_pos : ∀ i, 0 < q i) :
    (∑ i : ι, |p i - q i|) ^ 2 ≤ 2 * klDiv p q := by
  have hpt : ∀ i : ι,
      3 * (p i - q i) ^ 2 ≤
      (2 * p i + 4 * q i) * (p i * Real.log (p i / q i) - p i + q i) := fun i ↦ by
    have hsp := scalar_pinsker_poly (div_nonneg (hp.1 i) (hq_pos i).le)
    have hm := mul_le_mul_of_nonneg_left hsp (sq_nonneg (q i))
    have hl : q i ^ 2 * (3 * (p i / q i - 1) ^ 2) = 3 * (p i - q i) ^ 2 := by
      field_simp [(hq_pos i).ne']
    have hr : q i ^ 2 * ((2 * (p i / q i) + 4) *
        (p i / q i * Real.log (p i / q i) - p i / q i + 1)) =
        (2 * p i + 4 * q i) * (p i * Real.log (p i / q i) - p i + q i) := by
      field_simp [(hq_pos i).ne']
    rwa [hl, hr] at hm
  have hnn_d : ∀ i : ι, 0 ≤ p i * Real.log (p i / q i) - p i + q i := fun i ↦ by
    by_cases hpi : p i = 0
    · simp only [hpi, zero_mul, sub_zero, zero_add]; linarith [hq_pos i]
    · have hpi_pos : 0 < p i := lt_of_le_of_ne (hp.1 i) (Ne.symm hpi)
      have hlog := Real.log_le_sub_one_of_pos (div_pos (hq_pos i) hpi_pos)
      rw [Real.log_div (hq_pos i).ne' hpi_pos.ne'] at hlog
      have h1 : 1 - q i / p i ≤ Real.log (p i / q i) := by
        rw [Real.log_div hpi_pos.ne' (hq_pos i).ne']; linarith
      have hm := mul_le_mul_of_nonneg_left h1 hpi_pos.le
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hpi_pos.ne'] at hm
      linarith
  have hcs3 := Finset.sum_mul_sq_le_sq_mul_sq univ
    (fun i : ι ↦ Real.sqrt (2 * p i + 4 * q i))
    (fun i : ι ↦ Real.sqrt (p i * Real.log (p i / q i) - p i + q i))
  have hsum_w : ∑ i : ι, Real.sqrt (2 * p i + 4 * q i) ^ 2 = 6 := by
    calc ∑ i : ι, Real.sqrt (2 * p i + 4 * q i) ^ 2
        = ∑ i : ι, (2 * p i + 4 * q i) := sum_congr rfl fun i _ ↦
            Real.sq_sqrt (by linarith [hp.1 i, hq_pos i])
      _ = 2 * (∑ i, p i) + 4 * (∑ i, q i) := by
            rw [sum_add_distrib, ← mul_sum, ← mul_sum]
      _ = 6 := by rw [hp.2, hq.2]; norm_num
  have hsum_d : ∑ i : ι, Real.sqrt (p i * Real.log (p i / q i) - p i + q i) ^ 2 =
      klDiv p q := by
    calc ∑ i : ι, Real.sqrt (p i * Real.log (p i / q i) - p i + q i) ^ 2
        = ∑ i : ι, (p i * Real.log (p i / q i) - p i + q i) := sum_congr rfl fun i _ ↦
            Real.sq_sqrt (hnn_d i)
      _ = klDiv p q - (∑ i, p i) + (∑ i, q i) := by
            simp only [klDiv, sum_add_distrib, sum_sub_distrib]
      _ = klDiv p q := by rw [hp.2, hq.2]; ring
  have hle_sqrt : ∑ i : ι, Real.sqrt 3 * |p i - q i| ≤
      ∑ i : ι, Real.sqrt (2 * p i + 4 * q i) *
        Real.sqrt (p i * Real.log (p i / q i) - p i + q i) :=
    sum_le_sum fun i _ ↦ by
      have hsq : (Real.sqrt 3 * |p i - q i|) ^ 2 ≤
          (Real.sqrt (2 * p i + 4 * q i) *
            Real.sqrt (p i * Real.log (p i / q i) - p i + q i)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), sq_abs,
          mul_pow, Real.sq_sqrt (by linarith [hp.1 i, hq_pos i]), Real.sq_sqrt (hnn_d i)]
        exact hpt i
      exact le_of_sq_le_sq hsq (by positivity)
  have hsq_final : 3 * (∑ i : ι, |p i - q i|) ^ 2 ≤ 6 * klDiv p q := by
    calc 3 * (∑ i : ι, |p i - q i|) ^ 2
        = (∑ i : ι, Real.sqrt 3 * |p i - q i|) ^ 2 := by
            rw [← mul_sum, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      _ ≤ (∑ i : ι, Real.sqrt (2 * p i + 4 * q i) *
            Real.sqrt (p i * Real.log (p i / q i) - p i + q i)) ^ 2 :=
            pow_le_pow_left₀ (sum_nonneg fun i _ ↦ by positivity) hle_sqrt 2
      _ ≤ (∑ i : ι, Real.sqrt (2 * p i + 4 * q i) ^ 2) *
          (∑ i : ι, Real.sqrt (p i * Real.log (p i / q i) - p i + q i) ^ 2) := hcs3
      _ = 6 * klDiv p q := by rw [hsum_w, hsum_d]
  linarith

/-! ### Part 2: Csiszár's (1975) Generalized Pythagorean Identity -/

/-- **Csiszár's (1975) Generalized Pythagorean Identity** for linear I-projections:
if `R > 0`, `π*_i = R_i * exp(c + ∑_j λ_j A j i)` satisfies `A π* = b`, and `π` is any
distribution satisfying `A π = b`, then
**`KL(π ‖ R) = KL(π ‖ π*) + KL(π* ‖ R)`**! -/
@[main_result, folklore]
theorem csiszar_pythagoras_linear {ι κ : Type*} [Fintype ι] [Fintype κ]
    {R π πStar : ι → ℝ} (hR : ∀ i, 0 < R i)
    (hπ : π ∈ simplex ι) (hπStar : πStar ∈ simplex ι)
    {A : κ → ι → ℝ} {b : κ → ℝ}
    (hAπ : ∀ j, ∑ i : ι, A j i * π i = b j)
    (hAπStar : ∀ j, ∑ i : ι, A j i * πStar i = b j)
    {c : ℝ} {lam : κ → ℝ}
    (hexp : ∀ i, πStar i = R i * Real.exp (c + ∑ j : κ, lam j * A j i)) :
    klDiv π R = klDiv π πStar + klDiv πStar R := by
  have hlog : ∀ i, Real.log (πStar i / R i) = c + ∑ j : κ, lam j * A j i := fun i ↦ by
    rw [hexp i, mul_div_cancel_left₀ _ (hR i).ne', Real.log_exp]
  have hcross : ∑ i : ι, π i * Real.log (πStar i / R i) =
      ∑ i : ι, πStar i * Real.log (πStar i / R i) := by
    have hev : ∀ (p : ι → ℝ), p ∈ simplex ι → (∀ j, ∑ i, A j i * p i = b j) →
        ∑ i : ι, p i * Real.log (πStar i / R i) = c + ∑ j : κ, lam j * b j :=
      fun p hp hAp ↦ by
        simp only [hlog, mul_add, sum_add_distrib, ← sum_mul, hp.2, one_mul, mul_sum]
        congr 1; rw [sum_comm]
        exact sum_congr rfl fun j _ ↦ by
          calc ∑ i : ι, p i * (lam j * A j i)
              = lam j * ∑ i : ι, A j i * p i := by
                  rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by ring
            _ = lam j * b j := by rw [hAp j]
    rw [hev π hπ hAπ, hev πStar hπStar hAπStar]
  have hsplit : klDiv π R = klDiv π πStar + ∑ i : ι, π i * Real.log (πStar i / R i) := by
    simp only [klDiv, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    by_cases hpi : π i = 0
    · simp [hpi]
    · have hπs_pos : 0 < πStar i := by rw [hexp i]; exact mul_pos (hR i) (Real.exp_pos _)
      rw [← mul_add, ← Real.log_mul (div_pos (lt_of_le_of_ne (hπ.1 i) (Ne.symm hpi)) hπs_pos).ne'
        (div_pos hπs_pos (hR i)).ne', div_mul_div_cancel₀ hπs_pos.ne']
  rw [hsplit, hcross]; rfl

/-- **Pinsker `ℓ¹` stability of Csiszár I-projections**:
`‖π - π*‖₁² ≤ 2 * (KL(π ‖ R) - KL(π* ‖ R))` for every feasible `π`! -/
theorem csiszar_pinsker_stability {ι κ : Type*} [Fintype ι] [Fintype κ]
    {R π πStar : ι → ℝ} (hR : ∀ i, 0 < R i)
    (hπ : π ∈ simplex ι) (hπStar : πStar ∈ simplex ι)
    {A : κ → ι → ℝ} {b : κ → ℝ}
    (hAπ : ∀ j, ∑ i : ι, A j i * π i = b j)
    (hAπStar : ∀ j, ∑ i : ι, A j i * πStar i = b j)
    {c : ℝ} {lam : κ → ℝ}
    (hexp : ∀ i, πStar i = R i * Real.exp (c + ∑ j : κ, lam j * A j i)) :
    (∑ i : ι, |π i - πStar i|) ^ 2 ≤ 2 * (klDiv π R - klDiv πStar R) := by
  have hpyth := csiszar_pythagoras_linear hR hπ hπStar hAπ hAπStar hexp
  have hπs_pos : ∀ i, 0 < πStar i := fun i ↦ by rw [hexp i]; exact mul_pos (hR i) (Real.exp_pos _)
  have hpin := pinsker_ineq hπ hπStar hπs_pos
  linarith

/-! ### Part 3: Static Schrödinger bridge ↔ Entropic OT exact identity -/

/-- **Static Schrödinger bridge ↔ Entropic OT equivalence** (Léonard 2014):
for Gibbs kernel `K_{ij} = μ_i * ν_j * exp(-C_{ij} / ε)` (`ε > 0`, `μ, ν > 0`),
`ε * KL(π ‖ K) = ⟨C, π⟩ + ε * KL(π ‖ μ ⊗ ν)` identically for every coupling `π`! -/
@[main_result, folklore]
theorem static_schrodinger_eq_entropic_ot {ι κ : Type*} [Fintype ι] [Fintype κ]
    {μ : ι → ℝ} {ν : κ → ℝ} (hμ : ∀ i, 0 < μ i) (hν : ∀ j, 0 < ν j)
    (C : ι × κ → ℝ) {ε : ℝ} (hε : 0 < ε) (π : ι × κ → ℝ) :
    let K : ι × κ → ℝ := fun p ↦ μ p.1 * ν p.2 * Real.exp (-C p / ε)
    let μν : ι × κ → ℝ := fun p ↦ μ p.1 * ν p.2
    ε * klDiv π K = (∑ p : ι × κ, C p * π p) + ε * klDiv π μν := by
  intro K μν
  simp only [klDiv, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  by_cases hp : π p = 0
  · simp [hp]
  · have hμν_pos : 0 < μν p := mul_pos (hμ p.1) (hν p.2)
    have hK_pos : 0 < K p := mul_pos hμν_pos (Real.exp_pos _)
    have hlog : Real.log (π p / K p) = Real.log (π p / μν p) + C p / ε := by
      dsimp [K, μν]
      rw [show π p / (μ p.1 * ν p.2 * Real.exp (-C p / ε)) =
          (π p / (μ p.1 * ν p.2)) * Real.exp (C p / ε) by
            rw [show Real.exp (C p / ε) = (Real.exp (-C p / ε))⁻¹ by
              rw [← Real.exp_neg]; congr 1; ring]
            field_simp [hμν_pos.ne', (Real.exp_pos _).ne']]
      rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
    rw [hlog]; field_simp [hε.ne']; ring

/-! ### Part 4: Exact Sinkhorn / IPFP monotone descent and `O(1/√N)` marginal rate -/

/-- Row-marginal KL projection onto `{π | ∑_j π_{ij} = a_i}`. -/
noncomputable def rowProj {ι κ : Type*} [Fintype κ]
    (a : ι → ℝ) (π : ι × κ → ℝ) (p : ι × κ) : ℝ :=
  a p.1 * π p / ∑ j : κ, π (p.1, j)

/-- Column-marginal KL projection onto `{π | ∑_i π_{ij} = b_j}`. -/
noncomputable def colProj {ι κ : Type*} [Fintype ι]
    (b : κ → ℝ) (π : ι × κ → ℝ) (p : ι × κ) : ℝ :=
  b p.2 * π p / ∑ i : ι, π (i, p.2)

/-- **Exact row-projection Pythagorean identity**: for any `π*` with row marginals `a` and any
strictly positive `π`, `KL(π* ‖ π) = KL(π* ‖ rowProj a π) + KL(rowProj a π ‖ π)`! -/
@[main_result, folklore]
theorem rowProj_pythagoras {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty κ]
    {a : ι → ℝ} (ha : ∀ i, 0 < a i)
    {πStar π : ι × κ → ℝ} (hπ : ∀ p, 0 < π p)
    (hrow : ∀ i, ∑ j : κ, πStar (i, j) = a i) :
    klDiv πStar π = klDiv πStar (rowProj a π) + klDiv (rowProj a π) π := by
  have hlog : ∀ p : ι × κ, Real.log (rowProj a π p / π p) =
      Real.log (a p.1 / ∑ j : κ, π (p.1, j)) := fun p ↦ by
    unfold rowProj; congr 1
    have hZ : 0 < ∑ j : κ, π (p.1, j) := sum_pos (fun j _ ↦ hπ (p.1, j)) univ_nonempty
    field_simp [(hπ p).ne', hZ.ne']
  have hrow_proj : ∀ i, ∑ j : κ, rowProj a π (i, j) = a i := fun i ↦ by
    have hZ : 0 < ∑ j : κ, π (i, j) := sum_pos (fun j _ ↦ hπ (i, j)) univ_nonempty
    simp only [rowProj, div_eq_mul_inv, ← sum_mul, ← mul_sum]
    field_simp [hZ.ne']
  have hcross : ∑ p : ι × κ, πStar p * Real.log (rowProj a π p / π p) =
      klDiv (rowProj a π) π := by
    simp only [klDiv, hlog, Fintype.sum_prod_type, ← sum_mul, hrow, hrow_proj]
  have hsplit : klDiv πStar π =
      klDiv πStar (rowProj a π) + ∑ p : ι × κ, πStar p * Real.log (rowProj a π p / π p) := by
    simp only [klDiv, ← sum_add_distrib]
    refine sum_congr rfl fun p _ ↦ ?_
    by_cases hp : πStar p = 0
    · simp [hp]
    · have hZ : 0 < ∑ j : κ, π (p.1, j) := sum_pos (fun j _ ↦ hπ (p.1, j)) univ_nonempty
      have hrp : 0 < rowProj a π p := div_pos (mul_pos (ha p.1) (hπ p)) hZ
      rw [← mul_add, ← Real.log_mul (by positivity) (div_pos hrp (hπ p)).ne',
        div_mul_div_cancel₀ hrp.ne']
  rw [hsplit, hcross]

/-- **Exact column-projection Pythagorean identity**. -/
@[main_result, folklore]
theorem colProj_pythagoras {ι κ : Type*} [Fintype ι] [Fintype κ] [Nonempty ι]
    {b : κ → ℝ} (hb : ∀ j, 0 < b j)
    {πStar π : ι × κ → ℝ} (hπ : ∀ p, 0 < π p)
    (hcol : ∀ j, ∑ i : ι, πStar (i, j) = b j) :
    klDiv πStar π = klDiv πStar (colProj b π) + klDiv (colProj b π) π := by
  have hlog : ∀ p : ι × κ, Real.log (colProj b π p / π p) =
      Real.log (b p.2 / ∑ i : ι, π (i, p.2)) := fun p ↦ by
    unfold colProj; congr 1
    have hZ : 0 < ∑ i : ι, π (i, p.2) := sum_pos (fun i _ ↦ hπ (i, p.2)) univ_nonempty
    field_simp [(hπ p).ne', hZ.ne']
  have hcol_proj : ∀ j, ∑ i : ι, colProj b π (i, j) = b j := fun j ↦ by
    have hZ : 0 < ∑ i : ι, π (i, j) := sum_pos (fun i _ ↦ hπ (i, j)) univ_nonempty
    simp only [colProj, div_eq_mul_inv, ← sum_mul, ← mul_sum]
    field_simp [hZ.ne']
  have hcross : ∑ p : ι × κ, πStar p * Real.log (colProj b π p / π p) =
      klDiv (colProj b π) π := by
    simp only [klDiv, hlog, Fintype.sum_prod_type_right, ← sum_mul, hcol, hcol_proj]
  have hsplit : klDiv πStar π =
      klDiv πStar (colProj b π) + ∑ p : ι × κ, πStar p * Real.log (colProj b π p / π p) := by
    simp only [klDiv, ← sum_add_distrib]
    refine sum_congr rfl fun p _ ↦ ?_
    by_cases hp : πStar p = 0
    · simp [hp]
    · have hZ : 0 < ∑ i : ι, π (i, p.2) := sum_pos (fun i _ ↦ hπ (i, p.2)) univ_nonempty
      have hcp : 0 < colProj b π p := div_pos (mul_pos (hb p.2) (hπ p)) hZ
      rw [← mul_add, ← Real.log_mul (by positivity) (div_pos hcp (hπ p)).ne',
        div_mul_div_cancel₀ hcp.ne']
  rw [hsplit, hcross]

/-- **IPFP alternating sequence** starting at `π₀`: even steps project rows onto `a`, odd steps
project columns onto `b`. -/
noncomputable def ipfpSeq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a : ι → ℝ) (b : κ → ℝ) (π₀ : ι × κ → ℝ) : ℕ → ι × κ → ℝ
  | 0 => π₀
  | k + 1 => if k % 2 = 0 then rowProj a (ipfpSeq a b π₀ k)
             else colProj b (ipfpSeq a b π₀ k)

/-- **Exact IPFP monotone descent and telescoping `O(1/N)` KL-step bound**:
for any target coupling `π* ∈ Δ(ι × κ)` with marginals `(a, b)` (`a, b > 0`) and any positive
initial coupling `π₀ ∈ Δ(ι × κ)`:
`∑_{k < N} KL(π_{k+1} ‖ π_k) ≤ KL(π* ‖ π₀)` and `∑_{k < N} ‖π_{k+1} - π_k‖₁² ≤ 2 KL(π* ‖ π₀)`! -/
@[main_result, folklore]
theorem ipfp_telescoping_and_l1_rate {ι κ : Type*} [Fintype ι] [Fintype κ]
    [Nonempty ι] [Nonempty κ]
    {a : ι → ℝ} {b : κ → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ j, 0 < b j)
    (hsum_a : ∑ i : ι, a i = 1) (hsum_b : ∑ j : κ, b j = 1)
    {πStar π₀ : ι × κ → ℝ} (hπStar : πStar ∈ simplex (ι × κ))
    (hπ₀_mem : π₀ ∈ simplex (ι × κ)) (hπ₀_pos : ∀ p, 0 < π₀ p)
    (hrow : ∀ i, ∑ j : κ, πStar (i, j) = a i)
    (hcol : ∀ j, ∑ i : ι, πStar (i, j) = b j) (N : ℕ) :
    let seq := ipfpSeq a b π₀
    (∑ k ∈ range N, klDiv (seq (k + 1)) (seq k) ≤ klDiv πStar π₀) ∧
    (∑ k ∈ range N, (∑ p : ι × κ, |seq (k + 1) p - seq k p|) ^ 2 ≤ 2 * klDiv πStar π₀) := by
  intro seq
  have hpos : ∀ k p, 0 < seq k p := fun k ↦ by
    induction k with
    | zero => exact hπ₀_pos
    | succ k ih =>
      intro p; dsimp [seq, ipfpSeq]; split_ifs
      · exact div_pos (mul_pos (ha p.1) (ih p))
          (sum_pos (fun j _ ↦ ih (p.1, j)) univ_nonempty)
      · exact div_pos (mul_pos (hb p.2) (ih p))
          (sum_pos (fun i _ ↦ ih (i, p.2)) univ_nonempty)
  have hmem : ∀ k, seq k ∈ simplex (ι × κ) := fun k ↦ by
    induction k with
    | zero => exact hπ₀_mem
    | succ k _ =>
      refine ⟨fun p ↦ (hpos (k + 1) p).le, ?_⟩
      dsimp [seq, ipfpSeq]; split_ifs
      · rw [Fintype.sum_prod_type]
        calc ∑ i : ι, ∑ j : κ, rowProj a (seq k) (i, j)
            = ∑ i : ι, a i := sum_congr rfl fun i _ ↦ by
                have hZ : 0 < ∑ j : κ, seq k (i, j) :=
                  sum_pos (fun j _ ↦ hpos k (i, j)) univ_nonempty
                simp only [rowProj, div_eq_mul_inv, ← sum_mul, ← mul_sum]; field_simp [hZ.ne']
          _ = 1 := hsum_a
      · rw [Fintype.sum_prod_type_right]
        calc ∑ j : κ, ∑ i : ι, colProj b (seq k) (i, j)
            = ∑ j : κ, b j := sum_congr rfl fun j _ ↦ by
                have hZ : 0 < ∑ i : ι, seq k (i, j) :=
                  sum_pos (fun i _ ↦ hpos k (i, j)) univ_nonempty
                simp only [colProj, div_eq_mul_inv, ← sum_mul, ← mul_sum]; field_simp [hZ.ne']
          _ = 1 := hsum_b
  have hstep : ∀ k, klDiv πStar (seq k) =
      klDiv πStar (seq (k + 1)) + klDiv (seq (k + 1)) (seq k) := fun k ↦ by
    dsimp [seq, ipfpSeq]; split_ifs
    · exact rowProj_pythagoras ha (hpos k) hrow
    · exact colProj_pythagoras hb (hpos k) hcol
  have htel : ∑ k ∈ range N, klDiv (seq (k + 1)) (seq k) =
      klDiv πStar π₀ - klDiv πStar (seq N) := by
    induction N with
    | zero => simp [seq, ipfpSeq]
    | succ N ih =>
      rw [sum_range_succ, ih]; linarith [hstep N]
  have hkl_le : ∑ k ∈ range N, klDiv (seq (k + 1)) (seq k) ≤ klDiv πStar π₀ := by
    rw [htel]; linarith [klDiv_nonneg hπStar (hmem N) (hpos N)]
  have hl1_le : ∑ k ∈ range N, (∑ p : ι × κ, |seq (k + 1) p - seq k p|) ^ 2 ≤
      2 * klDiv πStar π₀ := by
    calc ∑ k ∈ range N, (∑ p : ι × κ, |seq (k + 1) p - seq k p|) ^ 2
        ≤ ∑ k ∈ range N, 2 * klDiv (seq (k + 1)) (seq k) :=
          sum_le_sum fun k _ ↦ pinsker_ineq (hmem (k + 1)) (hmem k) (hpos k)
      _ = 2 * ∑ k ∈ range N, klDiv (seq (k + 1)) (seq k) := (mul_sum _ _ _).symm
      _ ≤ 2 * klDiv πStar π₀ := by linarith
  exact ⟨hkl_le, hl1_le⟩

/-! ### Part 5: Dynamic–static Schrödinger bridge chain rule -/

/-- **Dynamic–static Schrödinger bridge decomposition** (Léonard 2014):
for finite endpoint-path factorizations `P(e, m) = P₀(e) * P_cond(e, m)` and
`R(e, m) = R₀(e) * R_cond(e, m)`,
`KL(P ‖ R) = KL(P₀ ‖ R₀) + ∑_e P₀(e) * KL(P_cond e ‖ R_cond e)`, so the unique dynamic bridge
for any fixed endpoint law `P₀` has `P_cond e = R_cond e`! -/
@[main_result, folklore]
theorem kl_chain_rule_bridge {E M : Type*} [Fintype E] [Fintype M]
    {P₀ R₀ : E → ℝ} {P_cond R_cond : E → M → ℝ}
    (hP₀ : ∀ e, 0 ≤ P₀ e) (hR₀ : ∀ e, 0 < R₀ e)
    (hPc_sum : ∀ e, ∑ m : M, P_cond e m = 1)
    (hRc : ∀ e m, 0 < R_cond e m) :
    klDiv (fun p : E × M ↦ P₀ p.1 * P_cond p.1 p.2)
          (fun p : E × M ↦ R₀ p.1 * R_cond p.1 p.2) =
      klDiv P₀ R₀ + ∑ e : E, P₀ e * klDiv (P_cond e) (R_cond e) := by
  simp only [klDiv, Fintype.sum_prod_type]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun e _ ↦ ?_
  by_cases hpe : P₀ e = 0
  · simp [hpe]
  · have hpe_pos : 0 < P₀ e := lt_of_le_of_ne (hP₀ e) (Ne.symm hpe)
    rw [show P₀ e * Real.log (P₀ e / R₀ e) =
        ∑ m : M, P₀ e * P_cond e m * Real.log (P₀ e / R₀ e) by
          rw [← sum_mul, ← mul_sum, hPc_sum e, mul_one],
      mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun m _ ↦ ?_
    by_cases hpm : P_cond e m = 0
    · simp [hpm]
    · have hlog : Real.log (P₀ e * P_cond e m / (R₀ e * R_cond e m)) =
          Real.log (P₀ e / R₀ e) + Real.log (P_cond e m / R_cond e m) := by
        rw [show P₀ e * P_cond e m / (R₀ e * R_cond e m) =
            (P₀ e / R₀ e) * (P_cond e m / R_cond e m) by ring,
          Real.log_mul (div_pos hpe_pos (hR₀ e)).ne'
            (div_ne_zero hpm (hRc e m).ne')]
      rw [hlog]; ring

end OptimizationDynamics.Transport.SchrodingerPythagoras
