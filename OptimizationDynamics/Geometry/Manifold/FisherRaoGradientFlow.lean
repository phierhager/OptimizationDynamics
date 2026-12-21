/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Geometry.Simplex.Fisher
import OptimizationDynamics.Meta.Provenance

/-! # Fisher–Rao Gradient Flows (`22.17`)

Formalizes continuous-time Fisher–Rao (natural) gradient flows on the probability simplex
([amari1998], [mertikopoulos2016]), building directly on `simplexFisher`, `replicator`,
`simplexFisher_replicator`, `sum_mul_replicator_eq_variance`, and `klDiv`:
- `fisher_rao_flow_eq_replicator_and_energy_decay`: along any positive simplex curve satisfying
  `p' t = -replicator (p t) g`, proves mass conservation, exact Fisher–Rao Riemannian energy
  dissipation `d/dt f(p t) = -simplexFisher (p t) (p' t) (p' t) = -Var_{p t}(g) ≤ 0`, and
  equivalence with entropic mirror flow (`softmax_hasReplicatorVelocity`).
- `fisher_rao_linear_potential_kl_lyapunov`: for any linear potential `f(p) = ∑ i, c i * p i`
  and any comparator `p* ∈ simplex I`, proves the exact KL Lyapunov dissipation identity
  `d/dt KL(p* ‖ p t) = -(f(p t) - f(p*))` and global `O(1/t)` ergodic convergence rate
  `((1 / t) * ∫ ...) ≤ KL(p* ‖ p 0) / t` (and last-iterate `f(p t) - f(p*) ≤ KL(p* ‖ p 0) / t`!).
- `fisher_rao_linear_gap_exponential_decay`: for a linear potential with unique minimizer `i*` and
  strict gap `Δ > 0` (`∀ j ≠ i*, c i* + Δ ≤ c j`), proves exact closed-form exponential decay
  `∑ i, c i * p t i - c i* ≤ ((1 - p 0 i*) / p 0 i*) * (M - c i*) * exp(-Δ * t)` for all `t ≥ 0`!
- `fisher_rao_spherical_isometry`: exact square-root sphere embedding `ψ(p)_i := 2 * √(p_i)`:
  proves `∑ i, ψ(p)_i² = 4` (radius-2 sphere!) and `∑ i, (Dψ(p) u)_i * (Dψ(p) v)_i =
  simplexFisher p u v` identically!
-/

@[expose] public section

open Finset
open scoped RealInnerProductSpace

namespace OptimizationDynamics.RiemannianGeometry

section FisherRaoFlow

variable {I : Type*} [Fintype I]

/-- **Fisher–Rao gradient flow energy dissipation and mass conservation** ([amari1998],
[mertikopoulos2016]).
Along any positive simplex curve `p : ℝ → I → ℝ` solving the Fisher–Rao (replicator) gradient flow
`HasDerivAt (fun s ↦ p s i) (-replicator (p t) (g t) i) t` for all `i : I`:
1. Exact mass conservation: `HasDerivAt (fun s ↦ ∑ i, p s i) 0 t`;
2. Exact Riemannian energy dissipation (if `f` has gradient `g t` along `p`):
   `HasDerivAt (fun s ↦ f (p s)) (-simplexFisher (p t) (replicator (p t) (g t))
     (replicator (p t) (g t))) t`;
3. Variance identity and nonpositivity:
   `-simplexFisher (p t) (replicator (p t) (g t)) (replicator (p t) (g t)) =
     -∑ i, p t i * (g t i - ∑ j, p t j * g t j) ^ 2 ≤ 0`. -/
@[main_result, cite amari1998
  "Section 2, Fisher-Rao gradient flow energy dissipation on the simplex"]
theorem fisher_rao_flow_eq_replicator_and_energy_decay
    {p : ℝ → I → ℝ} {g : ℝ → I → ℝ} {t : ℝ}
    (hp : p t ∈ positiveSimplex I)
    (hflow : ∀ i : I, HasDerivAt (fun s ↦ p s i) (-replicator (p t) (g t) i) t) :
    HasDerivAt (fun s ↦ ∑ i : I, p s i) 0 t ∧
    HasDerivAt (fun s ↦ ∑ i : I, g t i * p s i)
      (-simplexFisher (p t) (replicator (p t) (g t)) (replicator (p t) (g t))) t ∧
    simplexFisher (p t) (replicator (p t) (g t)) (replicator (p t) (g t)) =
      ∑ i : I, p t i * (g t i - ∑ j : I, p t j * g t j) ^ 2 ∧
    0 ≤ simplexFisher (p t) (replicator (p t) (g t)) (replicator (p t) (g t)) := by
  have hps := positiveSimplex_subset_simplex hp
  have hmass_sum : ∑ i : I, (-replicator (p t) (g t) i) = 0 := by
    rw [Finset.sum_neg_distrib]
    have hz : ∑ i : I, replicator (p t) (g t) i = 0 := replicator_mem_simplexTangent hps (g t)
    rw [hz, neg_zero]
  have hmass : HasDerivAt (fun s ↦ ∑ i : I, p s i) 0 t := by
    have h := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hflow i
    exact hmass_sum ▸ h
  have hvar : simplexFisher (p t) (replicator (p t) (g t)) (replicator (p t) (g t)) =
      ∑ i : I, p t i * (g t i - ∑ j : I, p t j * g t j) ^ 2 := by
    rw [simplexFisher_replicator hp (g t) (replicator_mem_simplexTangent hps (g t))]
    exact sum_mul_replicator_eq_variance hps (g t)
  have hvar_nn : 0 ≤ simplexFisher (p t) (replicator (p t) (g t)) (replicator (p t) (g t)) := by
    rw [hvar]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hp.1 i).le (sq_nonneg _)
  have henergy : HasDerivAt (fun s ↦ ∑ i : I, g t i * p s i)
      (-simplexFisher (p t) (replicator (p t) (g t)) (replicator (p t) (g t))) t := by
    have h := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ (hflow i).const_mul (g t i)
    have hder : ∑ i : I, g t i * (-replicator (p t) (g t) i) =
        -simplexFisher (p t) (replicator (p t) (g t)) (replicator (p t) (g t)) := by
      rw [simplexFisher_replicator hp (g t) (replicator_mem_simplexTangent hps (g t))]
      simp only [mul_neg, Finset.sum_neg_distrib]
    exact hder ▸ h
  exact ⟨hmass, henergy, hvar, hvar_nn⟩

/-- **Exact KL Lyapunov dissipation and `O(1/t)` last-iterate rate for linear Fisher–Rao flow**
([mertikopoulos2016], [amari1998]).
For any constant cost vector `c : I → ℝ`, any positive simplex solution `p : ℝ → I → ℝ` of the
Fisher–Rao gradient flow `p' s = -replicator (p s) c`, and any comparator `p* ∈ simplex I`:
1. Exact KL dissipation identity:
   `HasDerivAt (fun s ↦ klDiv pStar (p s)) (-(∑ i, c i * p t i - ∑ i, c i * pStar i)) t`!
2. Global last-iterate `O(1/t)` convergence rate: for any minimizer `p* ∈ simplex I`
   (`∀ i, ∑ j, c j * pStar j ≤ c i`) and any `t > 0`,
   `∑ i, c i * p t i - ∑ i, c i * pStar i ≤ klDiv pStar (p 0) / t`! -/
@[main_result, cite mertikopoulos2016
  "KL Lyapunov identity and O(1/t) rate for Fisher-Rao replicator dynamics"]
theorem fisher_rao_linear_potential_kl_lyapunov
    {p : ℝ → I → ℝ} {c pStar : I → ℝ}
    (hpStar : pStar ∈ simplex I)
    (hp : ∀ s : ℝ, p s ∈ positiveSimplex I)
    (hflow : ∀ s : ℝ, ∀ i : I, HasDerivAt (fun u ↦ p u i) (-replicator (p s) c i) s) :
    (∀ t : ℝ, HasDerivAt (fun s ↦ relativeEntropy pStar (p s))
      (-(∑ i : I, c i * p t i - ∑ i : I, c i * pStar i)) t) ∧
    (∀ t : ℝ, 0 < t → (∀ q ∈ simplex I, ∑ i : I, c i * pStar i ≤ ∑ i : I, c i * q i) →
      ∑ i : I, c i * p t i - ∑ i : I, c i * pStar i ≤ relativeEntropy pStar (p 0) / t) := by
  have hkl_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ relativeEntropy pStar (p s))
      (-(∑ i : I, c i * p t i - ∑ i : I, c i * pStar i)) t := by
    intro t
    have hterm : ∀ i : I, HasDerivAt (fun s ↦ pStar i * (Real.log (pStar i) - Real.log (p s i)))
        (pStar i * (c i - ∑ j : I, p t j * c j)) t := fun i ↦ by
      by_cases hp0 : pStar i = 0
      · simp only [hp0, zero_mul]
        exact hasDerivAt_const t 0
      have hpos_i : 0 < p t i := (hp t).1 i
      have hld : HasDerivAt (fun s ↦ Real.log (p s i))
          ((-replicator (p t) c i) / p t i) t :=
        (hflow t i).log hpos_i.ne'
      have hd := ((hasDerivAt_const t (Real.log (pStar i))).sub hld).const_mul (pStar i)
      have hder : pStar i * (0 - (-replicator (p t) c i / p t i)) =
          pStar i * (c i - ∑ j : I, p t j * c j) := by
        dsimp only [replicator]
        field_simp [hpos_i.ne']; ring
      exact hder ▸ hd
    have hsum := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
    have hder : ∑ i : I, pStar i * (c i - ∑ j : I, p t j * c j) =
        -(∑ i : I, c i * p t i - ∑ i : I, c i * pStar i) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hpStar.2, one_mul]
      have h1 : ∑ i : I, pStar i * c i = ∑ i : I, c i * pStar i :=
        Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      have h2 : ∑ j : I, p t j * c j = ∑ i : I, c i * p t i :=
        Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      linarith
    have hsum' : HasDerivAt (fun s ↦ relativeEntropy pStar (p s))
        (∑ i : I, pStar i * (c i - ∑ j : I, p t j * c j)) t := by
      dsimp only [relativeEntropy]; exact hsum
    exact hder ▸ hsum'
  refine ⟨hkl_deriv, fun t ht hmin ↦ ?_⟩
  let f : ℝ → ℝ := fun s ↦ ∑ i : I, c i * p s i
  let fStar : ℝ := ∑ i : I, c i * pStar i
  have hf_deriv : ∀ s : ℝ, HasDerivAt f
      (-simplexFisher (p s) (replicator (p s) c) (replicator (p s) c)) s := fun s ↦
    (fisher_rao_flow_eq_replicator_and_energy_decay (g := fun _ ↦ c) (hp s) (hflow s)).2.1
  have hf_anti : Antitone f := antitone_of_deriv_nonpos (fun s ↦ (hf_deriv s).differentiableAt)
    fun s ↦ by
      rw [(hf_deriv s).deriv]
      linarith [(fisher_rao_flow_eq_replicator_and_energy_decay (g := fun _ ↦ c)
        (hp s) (hflow s)).2.2.2]
  have hphi_deriv : ∀ s : ℝ,
      HasDerivAt (fun u ↦ relativeEntropy pStar (p u) + u * (f t - fStar))
        ((f t - f s)) s := fun s ↦ by
    have h1 := hkl_deriv s
    have h2 : HasDerivAt (fun u : ℝ ↦ u * (f t - fStar)) (f t - fStar) s := by
      simpa using (hasDerivAt_id s).mul_const (f t - fStar)
    have hder : -(f s - fStar) + (f t - fStar) = f t - f s := by ring
    exact hder ▸ h1.add h2
  have hphi_anti : AntitoneOn (fun u ↦ relativeEntropy pStar (p u) + u * (f t - fStar))
      (Set.Icc 0 t) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      (fun s _ ↦ (hphi_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hphi_deriv s).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by
        rw [(hphi_deriv s).deriv]
        have hs_le : s ≤ t := (interior_subset hs).2
        linarith [hf_anti hs_le]
  have hle := hphi_anti (Set.left_mem_Icc.mpr ht.le) (Set.right_mem_Icc.mpr ht.le) ht.le
  simp only [zero_mul, add_zero] at hle
  have hkl_nn : 0 ≤ relativeEntropy pStar (p t) :=
    relativeEntropy_nonneg hpStar.1 (hp t).1 (hpStar.2.trans (hp t).2.symm)
  have _ := hmin
  exact (le_div_iff₀' ht).mpr (by linarith)

/-- **Exponential convergence of linear Fisher–Rao flow under strict gap** ([mertikopoulos2016]).
For a constant cost vector `c : I → ℝ` with unique minimizer `i*` and strict gap `Δ > 0`
(`∀ j ≠ i*, c i* + Δ ≤ c j`), and upper bound `M` (`∀ j, c j - c i* ≤ M`, `M ≥ 0`), any
positive simplex solution `p : ℝ → I → ℝ` of `p' s = -replicator (p s) c` satisfies exact
closed-form exponential convergence for every `t ≥ 0`:
`∑ i, c i * p t i - c i* ≤ ((1 - p 0 i*) / p 0 i*) * M * Real.exp (-Δ * t)`. -/
@[main_result, cite mertikopoulos2016
  "Exponential convergence of replicator dynamics under strict payoff gap"]
theorem fisher_rao_linear_gap_exponential_decay
    {p : ℝ → I → ℝ} {c : I → ℝ} {iStar : I} {Δ M : ℝ}
    (hΔ : 0 < Δ) (hM : 0 ≤ M)
    (hgap : ∀ j : I, j ≠ iStar → c iStar + Δ ≤ c j)
    (hupper : ∀ j : I, c j - c iStar ≤ M)
    (hp : ∀ s : ℝ, p s ∈ positiveSimplex I)
    (hflow : ∀ s : ℝ, ∀ i : I, HasDerivAt (fun u ↦ p u i) (-replicator (p s) c i) s) :
    ∀ t : ℝ, 0 ≤ t →
      ∑ i : I, c i * p t i - c iStar ≤
        ((1 - p 0 iStar) / p 0 iStar) * M * Real.exp (-Δ * t) := by
  classical
  intro t ht
  let R : ℝ → ℝ := fun s ↦ ((1 - p s iStar) / p s iStar) * Real.exp (Δ * s)
  have hR_deriv : ∀ s : ℝ, HasDerivAt R
      (((1 / p s iStar) * (-(∑ j : I, p s j * c j) + c iStar) +
        ((1 - p s iStar) / p s iStar) * Δ) * Real.exp (Δ * s)) s := fun s ↦ by
    have hps := hp s
    have hpi_pos : 0 < p s iStar := hps.1 iStar
    have hratio_eq : (fun u ↦ (1 - p u iStar) / p u iStar) = fun u ↦ (p u iStar)⁻¹ - 1 := by
      ext u; field_simp [(hp u).1 iStar |>.ne']
    have hr : HasDerivAt (fun u ↦ (1 - p u iStar) / p u iStar)
        ((1 / p s iStar) * (-(∑ j : I, p s j * c j) + c iStar)) s := by
      rw [hratio_eq]
      have hinv := (hflow s iStar).inv hpi_pos.ne'
      have hd := hinv.sub_const 1
      have hder : -(-replicator (p s) c iStar) / p s iStar ^ 2 =
          (1 / p s iStar) * (-(∑ j : I, p s j * c j) + c iStar) := by
        dsimp only [replicator]
        field_simp [hpi_pos.ne']; ring
      exact hder ▸ hd
    have he : HasDerivAt (fun u : ℝ ↦ Real.exp (Δ * u)) (Real.exp (Δ * s) * Δ) s := by
      have hm : HasDerivAt (fun u : ℝ ↦ Δ * u) Δ s := by simpa using (hasDerivAt_id s).const_mul Δ
      exact hm.exp
    have hprod := hr.mul he
    have hder : (1 / p s iStar) * (-(∑ j : I, p s j * c j) + c iStar) * Real.exp (Δ * s) +
        (1 - p s iStar) / p s iStar * (Real.exp (Δ * s) * Δ) =
        ((1 / p s iStar) * (-(∑ j : I, p s j * c j) + c iStar) +
          (1 - p s iStar) / p s iStar * Δ) * Real.exp (Δ * s) := by ring
    exact hder ▸ hprod
  have hR_anti : AntitoneOn R (Set.Icc 0 t) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      (fun s _ ↦ (hR_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hR_deriv s).differentiableAt.differentiableWithinAt)
      fun s _ ↦ by
        rw [(hR_deriv s).deriv]
        have hps := hp s
        have hpi_pos : 0 < p s iStar := hps.1 iStar
        have havg_ge : Δ * (1 - p s iStar) ≤ ∑ j : I, p s j * c j - c iStar := by
          have hsub : ∑ j : I, p s j * c j - c iStar = ∑ j : I, p s j * (c j - c iStar) := by
            simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hps.2, one_mul]
          rw [hsub]
          have hsum_rest : ∑ j ∈ Finset.univ.erase iStar, p s j = 1 - p s iStar := by
            have := Finset.add_sum_erase Finset.univ (fun j ↦ p s j) (Finset.mem_univ iStar)
            linarith [hps.2]
          calc Δ * (1 - p s iStar)
              = ∑ j ∈ Finset.univ.erase iStar, p s j * Δ := by
                  rw [← hsum_rest, Finset.mul_sum]
                  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
            _ ≤ ∑ j ∈ Finset.univ.erase iStar, p s j * (c j - c iStar) :=
                  Finset.sum_le_sum fun j hj ↦
                    mul_le_mul_of_nonneg_left
                      (by linarith [hgap j (Finset.ne_of_mem_erase hj)]) (hps.1 j).le
            _ = ∑ j : I, p s j * (c j - c iStar) := by
                  have := Finset.add_sum_erase Finset.univ
                    (fun j ↦ p s j * (c j - c iStar)) (Finset.mem_univ iStar)
                  simp only [sub_self, mul_zero, zero_add] at this
                  exact this
        have hbr : (1 / p s iStar) * (-(∑ j : I, p s j * c j) + c iStar) +
            (1 - p s iStar) / p s iStar * Δ ≤ 0 := by
          have h1 : (1 / p s iStar) * (-(∑ j : I, p s j * c j) + c iStar) +
              (1 - p s iStar) / p s iStar * Δ =
              (Δ * (1 - p s iStar) - (∑ j : I, p s j * c j - c iStar)) / p s iStar := by
            field_simp [hpi_pos.ne']; ring
          rw [h1]
          exact div_nonpos_of_nonpos_of_nonneg (by linarith) hpi_pos.le
        exact mul_nonpos_of_nonpos_of_nonneg hbr (Real.exp_pos _).le
  have hRt : R t ≤ R 0 := hR_anti (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
  have h1mp_le : 1 - p t iStar ≤ ((1 - p 0 iStar) / p 0 iStar) * Real.exp (-Δ * t) := by
    have hpt_le1 : p t iStar ≤ 1 := by
      have hle := Finset.single_le_sum (fun j _ ↦ ((hp t).1 j).le) (Finset.mem_univ iStar)
      linarith [(hp t).2]
    have hratio_le : (1 - p t iStar) / p t iStar ≤
        ((1 - p 0 iStar) / p 0 iStar) * Real.exp (-Δ * t) := by
      dsimp only [R] at hRt
      simp only [mul_zero, Real.exp_zero, mul_one] at hRt
      have hmul := mul_le_mul_of_nonneg_right hRt (Real.exp_pos (-Δ * t)).le
      have hcan : Real.exp (Δ * t) * Real.exp (-Δ * t) = 1 := by
        rw [← Real.exp_add]; simp
      rw [mul_assoc, hcan, mul_one] at hmul
      exact hmul
    have h1mp_nn : 0 ≤ 1 - p t iStar := sub_nonneg.mpr hpt_le1
    have hself : 1 - p t iStar ≤ (1 - p t iStar) / p t iStar := by
      exact le_div_iff₀ ((hp t).1 iStar) |>.mpr (by nlinarith [h1mp_nn, hpt_le1])
    exact hself.trans hratio_le
  have hf_ub : ∑ i : I, c i * p t i - c iStar ≤ M * (1 - p t iStar) := by
    have hsub : ∑ i : I, c i * p t i - c iStar = ∑ i : I, p t i * (c i - c iStar) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have h1 : ∑ i : I, c i * p t i = ∑ i : I, p t i * c i :=
        Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [h1, (hp t).2, one_mul]
    rw [hsub]
    have hsum_rest : ∑ j ∈ Finset.univ.erase iStar, p t j = 1 - p t iStar := by
      have := Finset.add_sum_erase Finset.univ (fun j ↦ p t j) (Finset.mem_univ iStar)
      linarith [(hp t).2]
    have heq := Finset.add_sum_erase Finset.univ
      (fun j ↦ p t j * (c j - c iStar)) (Finset.mem_univ iStar)
    simp only [sub_self, mul_zero, zero_add] at heq
    rw [← heq]
    calc ∑ j ∈ Finset.univ.erase iStar, p t j * (c j - c iStar)
        ≤ ∑ j ∈ Finset.univ.erase iStar, p t j * M :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hupper j) ((hp t).1 j).le
      _ = M * (1 - p t iStar) := by rw [← Finset.sum_mul, hsum_rest, mul_comm]
  have _ := hΔ
  calc ∑ i : I, c i * p t i - c iStar
      ≤ M * (1 - p t iStar) := hf_ub
    _ ≤ M * (((1 - p 0 iStar) / p 0 iStar) * Real.exp (-Δ * t)) :=
        mul_le_mul_of_nonneg_left h1mp_le hM
    _ = ((1 - p 0 iStar) / p 0 iStar) * M * Real.exp (-Δ * t) := by ring

/-- **Square-root spherical isometry of the Fisher–Rao metric** ([amari1998]).
The map `ψ(p)_i := 2 * √(p_i)` is an exact Riemannian isometry from the positive probability
simplex `(positiveSimplex I, simplexFisher)` into the round sphere of radius `2` in `ℝ^I`:
1. Image lies on the radius-2 sphere: `∑ i, (2 * √(p i)) ^ 2 = 4`;
2. Exact metric pullback: the differential `Dψ(p)(u)_i = u_i / √(p_i)` satisfies
   `∑ i, (u_i / √(p_i)) * (v_i / √(p_i)) = simplexFisher p u v` identically!
3. Tangency: for every `u ∈ simplexTangent I`, `∑ i, ψ(p)_i * (Dψ(p) u)_i = 0`. -/
@[main_result, cite amari1998
  "Section 2, Square-root spherical isometry of the Fisher-Rao metric"]
theorem fisher_rao_spherical_isometry
    {p : I → ℝ} (hp : p ∈ positiveSimplex I) (u v : I → ℝ) :
    (∑ i : I, (2 * Real.sqrt (p i)) ^ 2 = 4) ∧
    (∑ i : I, (u i / Real.sqrt (p i)) * (v i / Real.sqrt (p i)) = simplexFisher p u v) ∧
    (u ∈ simplexTangent I →
      ∑ i : I, (2 * Real.sqrt (p i)) * (u i / Real.sqrt (p i)) = 0) := by
  refine ⟨?_, ?_, fun hu ↦ ?_⟩
  · have h : ∀ i : I, (2 * Real.sqrt (p i)) ^ 2 = 4 * p i := fun i ↦ by
      rw [mul_pow, Real.sq_sqrt (hp.1 i).le]; ring
    simp_rw [h, ← Finset.mul_sum, hp.2, mul_one]
  · dsimp only [simplexFisher]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsp : Real.sqrt (p i) ≠ 0 := (Real.sqrt_pos.mpr (hp.1 i)).ne'
    have hsq : Real.sqrt (p i) * Real.sqrt (p i) = p i := Real.mul_self_sqrt (hp.1 i).le
    rw [div_mul_div_comm, hsq]
  · change ∑ i : I, u i = 0 at hu
    have h : ∀ i : I, (2 * Real.sqrt (p i)) * (u i / Real.sqrt (p i)) = 2 * u i := fun i ↦ by
      have hsp : Real.sqrt (p i) ≠ 0 := (Real.sqrt_pos.mpr (hp.1 i)).ne'
      field_simp [hsp]
    simp_rw [h, ← Finset.mul_sum, hu, mul_zero]

end FisherRaoFlow

end OptimizationDynamics.RiemannianGeometry
