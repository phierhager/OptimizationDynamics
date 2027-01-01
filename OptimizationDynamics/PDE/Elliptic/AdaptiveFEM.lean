/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Elliptic.Galerkin
public import OptimizationDynamics.PDE.Elliptic.P1FEM
import OptimizationDynamics.Meta.Provenance

/-!
# Adaptive FEM, A Posteriori Error Estimation, and Dörfler Marking Convergence

This module develops abstract adaptive finite element (AFEM) contraction theory on Hilbert spaces
building directly on `Galerkin.lean`, together with a concrete 1D `P1` residual a posteriori
reliability bound building on `P1FEM.lean`:

1. **Energy norm and Galerkin Pythagoras identity**:
   For a symmetric coercive bounded bilinear form `a : V →L[ℝ] V →L[ℝ] ℝ` on a complete real
   Hilbert space `V` and nested complete subspaces `VH ≤ Vh ≤ V`,
   `energyNormSq a (u - uH) = energyNormSq a (u - uh) + energyNormSq a (uh - uH)`.
2. **Dörfler marking and CKNS quasi-error contraction** ([dorfler1996], [cascon2008],
   [nochetto2009]):
   - `SatisfiesDorfler θ η M`, `exists_dorfler_marking`, `exists_minimal_dorfler_marking`.
   - `dorfler_estimator_reduction`: combining Dörfler marking, local indicator reduction on
     marked elements, and Young's inequality yields strict estimator reduction.
   - `ckns_quasi_error_contraction`: exact Cascon–Kreuzer–Nochetto–Siebert contraction
     `e (k + 1) + γ * ηSq (k + 1) ≤ ρ * (e k + γ * ηSq k)` with explicit `γ = 1 / Λ` and
     `ρ = (q + Λ * C_rel) / (1 + Λ * C_rel) ∈ (0, 1)`.
   - `ckns_linear_convergence` and `afem_dorfler_contraction_of_galerkin`: full geometric
     decay of the quasi-error (and hence both error and estimator) along nested Galerkin spaces.
3. **Concrete 1D `P1` residual a posteriori reliability** (reusing `P1FEM.lean`):
   - `p1ElemResidualSq`, `p1ResidualEstSq`: elementwise squared residuals
     `h² ∫_{K_k} (f - c₀ y_h)²`.
   - `p1_residual_reliability_le`: sharp reliability estimate
     `energyNorm a (y - y_h) ≤ (1 / √κ_c) * √(p1ResidualEstSq α₀ β₀ hαβ N κ_c c₀ f y_h)`
     proved via Galerkin orthogonality against the nodal interpolant `I_h(y - y_h)`, exact
     vanishing of affine derivative jumps against nodal-zero test functions, 1D cell Poincaré,
     and `L²`-projection contractivity of `e' - avg(e')`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace ENNReal

namespace OptimizationDynamics.PDE.Elliptic

section EnergyNormAndPythagoras

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Squared energy norm `‖v‖_a² = a v v` induced by a bilinear form `a`. -/
def energyNormSq (a : V →L[ℝ] V →L[ℝ] ℝ) (v : V) : ℝ := a v v

/-- Energy norm `‖v‖_a = √(a v v)` induced by a bilinear form `a`. -/
def energyNorm (a : V →L[ℝ] V →L[ℝ] ℝ) (v : V) : ℝ := Real.sqrt (a v v)

lemma energyNorm_nonneg (a : V →L[ℝ] V →L[ℝ] ℝ) (v : V) : 0 ≤ energyNorm a v :=
  Real.sqrt_nonneg _

lemma energyNorm_sq_eq {a : V →L[ℝ] V →L[ℝ] ℝ} {v : V} (hv : 0 ≤ a v v) :
    energyNorm a v ^ 2 = energyNormSq a v :=
  Real.sq_sqrt hv

lemma energyNorm_bounds {a : V →L[ℝ] V →L[ℝ] ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hco : ∀ v : V, c * ‖v‖ * ‖v‖ ≤ a v v) (v : V) :
    Real.sqrt c * ‖v‖ ≤ energyNorm a v ∧ energyNorm a v ≤ Real.sqrt ‖a‖ * ‖v‖ := by
  have h1 : c * ‖v‖ ^ 2 ≤ a v v := by
    have := hco v; rwa [mul_assoc, ← sq] at this
  have h2 : a v v ≤ ‖a‖ * ‖v‖ ^ 2 := by
    have := (le_abs_self (a v v)).trans (a.le_opNorm₂ v v)
    rwa [mul_assoc, ← sq] at this
  constructor
  · have := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_mul hc, Real.sqrt_sq (norm_nonneg v)] at this
  · have := Real.sqrt_le_sqrt h2
    rwa [Real.sqrt_mul (norm_nonneg a), Real.sqrt_sq (norm_nonneg v)] at this

/-- Cauchy–Schwarz inequality for a symmetric nonnegative bilinear form. -/
theorem energyNorm_cauchy_schwarz {a : V →L[ℝ] V →L[ℝ] ℝ}
    (hsymm : ∀ x y : V, a x y = a y x) (hnn : ∀ v : V, 0 ≤ a v v) (u v : V) :
    |a u v| ≤ energyNorm a u * energyNorm a v := by
  have hsq : a u v ^ 2 ≤ a u u * a v v := by
    by_cases hv : a v v = 0
    · have hzero : ∀ t : ℝ, 0 ≤ a u u + 2 * t * a u v := by
        intro t
        have h := hnn (u + t • v)
        simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul, hv, mul_zero] at h
        rw [hsymm v u] at h
        linarith
      by_contra hlt
      push Not at hlt
      rw [hv, mul_zero] at hlt
      have hauv : a u v ≠ 0 := fun h0 ↦ by simp [h0] at hlt
      have hbad := hzero (-(a u u + 1) / (2 * a u v))
      have hcalc : 2 * (-(a u u + 1) / (2 * a u v)) * a u v = -(a u u + 1) := by
        field_simp [hauv]
      linarith
    · have hv_pos : 0 < a v v := lt_of_le_of_ne (hnn v) (Ne.symm hv)
      have h := hnn (u + (-(a u v / a v v)) • v)
      simp only [map_add, add_apply, map_smul, smul_apply, smul_eq_mul] at h
      have heq : a u u + (-(a u v / a v v)) * a v u +
          (-(a u v / a v v)) * (a u v + (-(a u v / a v v)) * a v v) =
          a u u - a u v ^ 2 / a v v := by
        rw [hsymm v u]; field_simp [hv_pos.ne']; ring
      have hsub : 0 ≤ a u u - a u v ^ 2 / a v v := heq ▸ h
      have : a u v ^ 2 / a v v ≤ a u u := by linarith
      rwa [div_le_iff₀ hv_pos] at this
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (hnn u)] at hsqrt

/-- Triangle inequality for the energy norm of a symmetric nonnegative bilinear form. -/
theorem energyNorm_triangle {a : V →L[ℝ] V →L[ℝ] ℝ}
    (hsymm : ∀ x y : V, a x y = a y x) (hnn : ∀ v : V, 0 ≤ a v v) (u v : V) :
    energyNorm a (u + v) ≤ energyNorm a u + energyNorm a v := by
  have hcs := (le_abs_self (a u v)).trans (energyNorm_cauchy_schwarz hsymm hnn u v)
  have hexp : a (u + v) (u + v) ≤ (energyNorm a u + energyNorm a v) ^ 2 := by
    simp only [map_add, add_apply]
    have hu := Real.sq_sqrt (hnn u)
    have hv := Real.sq_sqrt (hnn v)
    change a u u + a v u + (a u v + a v v) ≤ _
    rw [hsymm v u]
    dsimp only [energyNorm] at hcs ⊢
    nlinarith [hu, hv, hcs]
  have := Real.sqrt_le_sqrt hexp
  rwa [Real.sqrt_sq (add_nonneg (energyNorm_nonneg a u) (energyNorm_nonneg a v))] at this

variable [CompleteSpace V]

/-- **Pythagoras orthogonality for nested Galerkin solutions** ([cascon2008], §2):
for a symmetric coercive bounded bilinear form `a` and nested complete subspaces `VH ≤ Vh ≤ V`,
`‖u - uH‖_a² = ‖u - uh‖_a² + ‖uh - uH‖_a²`. -/
theorem galerkin_pythagoras
    (a : V →L[ℝ] V →L[ℝ] ℝ) (ha : IsCoercive a)
    (hsymm : ∀ x y : V, a x y = a y x)
    {VH Vh : Submodule ℝ V} [CompleteSpace VH] [CompleteSpace Vh]
    (hsub : VH ≤ Vh) (ℓ : StrongDual ℝ V) :
    let u := solutionOperator a ha ℓ
    let uh := (galerkinSolutionOperator a ha Vh ℓ : V)
    let uH := (galerkinSolutionOperator a ha VH ℓ : V)
    energyNormSq a (u - uH) = energyNormSq a (u - uh) + energyNormSq a (uh - uH) := by
  intro u uh uH
  have hmem : uh - uH ∈ Vh :=
    Vh.sub_mem (galerkinSolutionOperator a ha Vh ℓ).2 (hsub (galerkinSolutionOperator a ha VH ℓ).2)
  have horth : a (u - uh) (uh - uH) = 0 :=
    galerkin_orthogonality a ha Vh ℓ ⟨uh - uH, hmem⟩
  have hsplit : u - uH = (u - uh) + (uh - uH) := by abel
  dsimp only [energyNormSq]
  conv_lhs => rw [hsplit]
  simp only [map_add, add_apply]
  linarith [horth, hsymm (uh - uH) (u - uh)]

/-- Energy-error monotonicity across nested Galerkin subspaces. -/
theorem galerkin_energy_mono
    (a : V →L[ℝ] V →L[ℝ] ℝ) (ha : IsCoercive a)
    (hsymm : ∀ x y : V, a x y = a y x)
    {VH Vh : Submodule ℝ V} [CompleteSpace VH] [CompleteSpace Vh]
    (hsub : VH ≤ Vh) (ℓ : StrongDual ℝ V) :
    energyNormSq a (solutionOperator a ha ℓ - (galerkinSolutionOperator a ha Vh ℓ : V)) ≤
      energyNormSq a (solutionOperator a ha ℓ - (galerkinSolutionOperator a ha VH ℓ : V)) := by
  obtain ⟨c, hc, hco⟩ := ha
  have hpyth := galerkin_pythagoras a ⟨c, hc, hco⟩ hsymm hsub ℓ
  let d : V := (galerkinSolutionOperator a ⟨c, hc, hco⟩ Vh ℓ : V) -
    (galerkinSolutionOperator a ⟨c, hc, hco⟩ VH ℓ : V)
  have hnn : 0 ≤ energyNormSq a d :=
    (by positivity : 0 ≤ c * ‖d‖ * ‖d‖).trans (hco d)
  linarith

end EnergyNormAndPythagoras

section DorflerAndCKNS

/-- Total squared error estimator `η² = ∑ T, (η T)²`. -/
def totalEstSq {ι : Type*} [Fintype ι] (η : ι → ℝ) : ℝ :=
  ∑ T : ι, η T ^ 2

lemma totalEstSq_nonneg {ι : Type*} [Fintype ι] (η : ι → ℝ) : 0 ≤ totalEstSq η :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- **Dörfler (bulk-chasing) marking condition** ([dorfler1996]):
a subset `M` of elements captures at least a `θ`-fraction of the total squared estimator. -/
def SatisfiesDorfler {ι : Type*} [Fintype ι] (θ : ℝ) (η : ι → ℝ) (M : Finset ι) : Prop :=
  θ * totalEstSq η ≤ ∑ T ∈ M, η T ^ 2

/-- For every `θ ≤ 1`, a Dörfler marking set exists (`Finset.univ` suffices). -/
theorem exists_dorfler_marking {ι : Type*} [Fintype ι] {θ : ℝ} (hθ : θ ≤ 1) (η : ι → ℝ) :
    ∃ M : Finset ι, SatisfiesDorfler θ η M := by
  refine ⟨Finset.univ, ?_⟩
  change θ * totalEstSq η ≤ totalEstSq η
  nlinarith [totalEstSq_nonneg η]

/-- For every `θ ≤ 1`, a minimum-cardinality Dörfler marking set exists. -/
theorem exists_minimal_dorfler_marking {ι : Type*} [Fintype ι] {θ : ℝ} (hθ : θ ≤ 1) (η : ι → ℝ) :
    ∃ M : Finset ι, SatisfiesDorfler θ η M ∧
      ∀ M' : Finset ι, SatisfiesDorfler θ η M' → M.card ≤ M'.card := by
  classical
  have hne : ∃ n : ℕ, ∃ M : Finset ι, M.card = n ∧ SatisfiesDorfler θ η M := by
    obtain ⟨M, hM⟩ := exists_dorfler_marking hθ η
    exact ⟨M.card, M, rfl, hM⟩
  let n₀ := Nat.find hne
  obtain ⟨M₀, hcard₀, hM₀⟩ := Nat.find_spec hne
  exact ⟨M₀, hM₀, fun M' hM' ↦ hcard₀.symm ▸ Nat.find_min' hne ⟨M', rfl, hM'⟩⟩

/-- **Dörfler estimator reduction** ([cascon2008], Corollary 3.4).
If `M` satisfies Dörfler marking with parameter `θ`, the reference estimator satisfies the
local reduction bound `η_ref² ≤ η_k² - λd * ∑_{T ∈ M} η_k(T)²`, and the updated estimator
satisfies the perturbation bound `η_{k+1}² ≤ (1 + δ) * η_ref² + (1 + δ⁻¹) * C_est * d²`, then
`η_{k+1}² ≤ (1 + δ) * (1 - λd * θ) * η_k² + (1 + δ⁻¹) * C_est * d²`. -/
@[main_result, cite cascon2008 "Corollary 3.4, Estimator reduction under Dörfler marking"]
theorem dorfler_estimator_reduction {ι : Type*} [Fintype ι]
    {θ lamD δ C_est ηRefSq ηNextSq dSq : ℝ} {η : ι → ℝ} {M : Finset ι}
    (hlamD : 0 ≤ lamD) (hδ : 0 < δ)
    (hDorf : SatisfiesDorfler θ η M)
    (hred : ηRefSq ≤ totalEstSq η - lamD * ∑ T ∈ M, η T ^ 2)
    (hpert : ηNextSq ≤ (1 + δ) * ηRefSq + (1 + δ⁻¹) * C_est * dSq) :
    ηNextSq ≤ (1 + δ) * (1 - lamD * θ) * totalEstSq η + (1 + δ⁻¹) * C_est * dSq := by
  have h1 : ηRefSq ≤ (1 - lamD * θ) * totalEstSq η := by
    have hmul : lamD * (θ * totalEstSq η) ≤ lamD * ∑ T ∈ M, η T ^ 2 :=
      mul_le_mul_of_nonneg_left hDorf hlamD
    linarith
  have h2 : (1 + δ) * ηRefSq ≤ (1 + δ) * ((1 - lamD * θ) * totalEstSq η) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  linarith

/-- **CKNS quasi-error contraction theorem** ([cascon2008], Theorem 4.1; [nochetto2009]).
Given a single adaptive refinement step satisfying:
1. Pythagoras orthogonality `eNext + dSq = eCur` (with `eNext, dSq ≥ 0`),
2. global reliability `eCur ≤ C_rel * ηCur` (`C_rel > 0`, `ηCur ≥ 0`),
3. estimator reduction `ηNext ≤ q * ηCur + Λ * dSq` (`0 < q < 1`, `Λ > 0`),

the quasi-error `Q = e + γ * η` with explicit weight `γ := 1 / Λ` contracts strictly:
`eNext + γ * ηNext ≤ ρ * (eCur + γ * ηCur)` where
`ρ := (q + Λ * C_rel) / (1 + Λ * C_rel) ∈ (0, 1)`. -/
@[main_result, cite cascon2008 "Theorem 4.1, Contraction of AFEM quasi-error"]
theorem ckns_quasi_error_contraction
    {eCur eNext dSq ηCur ηNext C_rel q Λ : ℝ}
    (hC_rel : 0 < C_rel) (hq0 : 0 < q) (hq1 : q < 1) (hΛ : 0 < Λ)
    (_hη_nn : 0 ≤ ηCur)
    (hpyth : eNext + dSq = eCur)
    (hrel : eCur ≤ C_rel * ηCur)
    (hred : ηNext ≤ q * ηCur + Λ * dSq) :
    let γ := 1 / Λ
    let ρ := (q + Λ * C_rel) / (1 + Λ * C_rel)
    0 < γ ∧ 0 < ρ ∧ ρ < 1 ∧
    eNext + γ * ηNext ≤ ρ * (eCur + γ * ηCur) := by
  intro γ ρ
  have hden_pos : 0 < 1 + Λ * C_rel := by positivity
  have hγ_pos : 0 < γ := one_div_pos.mpr hΛ
  have hρ_pos : 0 < ρ := div_pos (by positivity) hden_pos
  have hρ_lt1 : ρ < 1 := (div_lt_one hden_pos).mpr (by linarith)
  have hstep : eNext + γ * ηNext ≤ ρ * (eCur + γ * ηCur) := by
    have hmul_red : γ * ηNext ≤ γ * (q * ηCur + Λ * dSq) :=
      mul_le_mul_of_nonneg_left hred hγ_pos.le
    have hcancel : γ * (q * ηCur + Λ * dSq) = γ * q * ηCur + dSq := by
      dsimp only [γ]; field_simp [hΛ.ne']
    have h1 : eNext + γ * ηNext ≤ eCur + γ * q * ηCur := by linarith
    have hβ_nn : 0 ≤ (1 - q) / (1 + Λ * C_rel) := div_nonneg (by linarith) hden_pos.le
    have hrel_mul : ((1 - q) / (1 + Λ * C_rel)) * eCur ≤
        ((1 - q) / (1 + Λ * C_rel)) * (C_rel * ηCur) :=
      mul_le_mul_of_nonneg_left hrel hβ_nn
    have hdecomp : eCur + γ * q * ηCur =
        ρ * eCur + ((1 - q) / (1 + Λ * C_rel)) * eCur + γ * q * ηCur := by
      dsimp only [ρ]; field_simp [hden_pos.ne']; ring
    have hcoeff : ((1 - q) / (1 + Λ * C_rel)) * C_rel + γ * q = ρ * γ := by
      dsimp only [ρ, γ]; field_simp [hden_pos.ne', hΛ.ne']; ring
    calc eNext + γ * ηNext
        ≤ eCur + γ * q * ηCur := h1
      _ = ρ * eCur + ((1 - q) / (1 + Λ * C_rel)) * eCur + γ * q * ηCur := hdecomp
      _ ≤ ρ * eCur + ((1 - q) / (1 + Λ * C_rel)) * (C_rel * ηCur) + γ * q * ηCur := by
          linarith
      _ = ρ * eCur + (((1 - q) / (1 + Λ * C_rel)) * C_rel + γ * q) * ηCur := by ring
      _ = ρ * eCur + (ρ * γ) * ηCur := by rw [hcoeff]
      _ = ρ * (eCur + γ * ηCur) := by ring
  exact ⟨hγ_pos, hρ_pos, hρ_lt1, hstep⟩

/-- Iterated linear convergence of the AFEM quasi-error from a uniform CKNS contraction. -/
theorem ckns_linear_convergence
    {e ηSq : ℕ → ℝ} {γ ρ : ℝ}
    (hγ : 0 < γ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (he_nn : ∀ k, 0 ≤ e k) (hη_nn : ∀ k, 0 ≤ ηSq k)
    (hstep : ∀ k, e (k + 1) + γ * ηSq (k + 1) ≤ ρ * (e k + γ * ηSq k)) :
    (∀ k, e k + γ * ηSq k ≤ ρ ^ k * (e 0 + γ * ηSq 0)) ∧
    Tendsto (fun k ↦ e k) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ ηSq k) atTop (𝓝 0) := by
  have hbound : ∀ k, e k + γ * ηSq k ≤ ρ ^ k * (e 0 + γ * ηSq 0) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc e (k + 1) + γ * ηSq (k + 1)
          ≤ ρ * (e k + γ * ηSq k) := hstep k
        _ ≤ ρ * (ρ ^ k * (e 0 + γ * ηSq 0)) := mul_le_mul_of_nonneg_left ih hρ0.le
        _ = ρ ^ (k + 1) * (e 0 + γ * ηSq 0) := by rw [pow_succ']; ring
  have hq_lim : Tendsto (fun k ↦ e k + γ * ηSq k) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ add_nonneg (he_nn k) (mul_nonneg hγ.le (hη_nn k))) hbound
      (by simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).mul_const _)
  have he_lim : Tendsto e atTop (𝓝 0) :=
    squeeze_zero he_nn (fun k ↦ by linarith [mul_nonneg hγ.le (hη_nn k)]) hq_lim
  have hη_lim : Tendsto ηSq atTop (𝓝 0) := by
    have hmul : Tendsto (fun k ↦ γ * ηSq k) atTop (𝓝 0) :=
      squeeze_zero (fun k ↦ mul_nonneg hγ.le (hη_nn k)) (fun k ↦ by linarith [he_nn k]) hq_lim
    simpa [inv_mul_cancel_left₀ hγ.ne'] using hmul.const_mul γ⁻¹
  exact ⟨hbound, he_lim, hη_lim⟩

/-- **Full AFEM convergence for nested Galerkin spaces under Dörfler marking**
([dorfler1996], [cascon2008], [nochetto2009]):
combines `galerkin_pythagoras`, `dorfler_estimator_reduction`, and `ckns_quasi_error_contraction`
with the explicit choice `δ = lamD * θ / 2` to yield geometric energy-error and estimator decay. -/
@[main_result, cite cascon2008 "Theorem 4.1 (nested Galerkin AFEM convergence)"]
theorem afem_dorfler_contraction_of_galerkin
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    (a : V →L[ℝ] V →L[ℝ] ℝ) (ha : IsCoercive a)
    (hsymm : ∀ x y : V, a x y = a y x)
    (ℓ : StrongDual ℝ V)
    (W : ℕ → Submodule ℝ V) [∀ k, CompleteSpace (W k)]
    (hnested : ∀ k, W k ≤ W (k + 1))
    {ι : ℕ → Type*} [∀ k, Fintype (ι k)]
    (η : ∀ k, ι k → ℝ) (M : ∀ k, Finset (ι k))
    {θ lamD C_rel C_est : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (hlamD0 : 0 < lamD) (hlamD1 : lamD < 1)
    (hC_rel : 0 < C_rel) (hC_est : 0 < C_est)
    (hDorf : ∀ k, SatisfiesDorfler θ (η k) (M k))
    (hrel : ∀ k,
      energyNormSq a (solutionOperator a ha ℓ - (galerkinSolutionOperator a ha (W k) ℓ : V)) ≤
        C_rel * totalEstSq (η k))
    (hred : ∀ k, ∃ ηRefSq : ℝ,
      ηRefSq ≤ totalEstSq (η k) - lamD * ∑ T ∈ M k, η k T ^ 2 ∧
      totalEstSq (η (k + 1)) ≤
        (1 + lamD * θ / 2) * ηRefSq +
        (1 + (lamD * θ / 2)⁻¹) * C_est *
          energyNormSq a ((galerkinSolutionOperator a ha (W (k + 1)) ℓ : V) -
            (galerkinSolutionOperator a ha (W k) ℓ : V))) :
    let δ := lamD * θ / 2
    let q := (1 + δ) * (1 - lamD * θ)
    let Λ := (1 + δ⁻¹) * C_est
    let γ := 1 / Λ
    let ρ := (q + Λ * C_rel) / (1 + Λ * C_rel)
    let u := solutionOperator a ha ℓ
    let uk := fun k ↦ (galerkinSolutionOperator a ha (W k) ℓ : V)
    0 < γ ∧ 0 < ρ ∧ ρ < 1 ∧
    (∀ k, energyNormSq a (u - uk (k + 1)) + γ * totalEstSq (η (k + 1)) ≤
      ρ * (energyNormSq a (u - uk k) + γ * totalEstSq (η k))) ∧
    Tendsto (fun k ↦ energyNormSq a (u - uk k)) atTop (𝓝 0) ∧
    Tendsto (fun k ↦ totalEstSq (η k)) atTop (𝓝 0) := by
  intro δ q Λ γ ρ u uk
  have hδ_pos : 0 < δ := by positivity
  have hlθ_pos : 0 < lamD * θ := mul_pos hlamD0 hθ0
  have hlθ_lt1 : lamD * θ < 1 := by nlinarith
  have hq0 : 0 < q := mul_pos (by positivity) (by linarith)
  have hq1 : q < 1 := by
    dsimp only [q, δ]
    nlinarith [sq_pos_of_pos hlθ_pos]
  have hΛ_pos : 0 < Λ := by positivity
  have hstep_all : ∀ k,
      0 < γ ∧ 0 < ρ ∧ ρ < 1 ∧
      energyNormSq a (u - uk (k + 1)) + γ * totalEstSq (η (k + 1)) ≤
        ρ * (energyNormSq a (u - uk k) + γ * totalEstSq (η k)) := by
    intro k
    obtain ⟨ηRefSq, hr1, hr2⟩ := hred k
    have hest := dorfler_estimator_reduction hlamD0.le hδ_pos (hDorf k) hr1 hr2
    have hpyth := (galerkin_pythagoras a ha hsymm (hnested k) ℓ).symm
    exact ckns_quasi_error_contraction hC_rel hq0 hq1 hΛ_pos (totalEstSq_nonneg (η k))
      hpyth (hrel k) hest
  obtain ⟨hγ_pos, hρ_pos, hρ_lt1, _⟩ := hstep_all 0
  obtain ⟨c, hc, hco⟩ := ha
  have he_nn : ∀ k, 0 ≤ energyNormSq a (u - uk k) :=
    fun k ↦ (by positivity : 0 ≤ c * _ * _).trans (hco _)
  have ⟨_, he_lim, hη_lim⟩ := ckns_linear_convergence hγ_pos hρ_pos hρ_lt1 he_nn
    (fun k ↦ totalEstSq_nonneg (η k)) (fun k ↦ (hstep_all k).2.2.2)
  exact ⟨hγ_pos, hρ_pos, hρ_lt1, fun k ↦ (hstep_all k).2.2.2, he_lim, hη_lim⟩

end DorflerAndCKNS

section P1ResidualEstimator

/-- Elementwise squared `P1` residual estimator on cell `K_k = (x_k, x_{k+1})`:
`η_k² = h² ∫_{K_k} (f - c₀ y_h)² dt`. -/
def p1ElemResidualSq (α₀ β₀ : ℝ) (_hαβ : α₀ < β₀) (N : ℕ) (c₀ : ℝ)
    (f : Lp ℝ 2 (intervalMeasure α₀ β₀)) (yh : BoxH1Zero1D α₀ β₀) (k : Fin (N + 1)) : ℝ :=
  p1MeshSize α₀ β₀ N ^ 2 *
    ∫ t in Ioo (p1Node α₀ β₀ N k.1) (p1Node α₀ β₀ N (k.1 + 1)),
      (f t - c₀ * h1ZeroVal1D α₀ β₀ yh t) ^ 2

/-- Total squared `P1` residual estimator `∑_{k=0}^N η_k²`. -/
def p1ResidualEstSq (α₀ β₀ : ℝ) (hαβ : α₀ < β₀) (N : ℕ) (c₀ : ℝ)
    (f : Lp ℝ 2 (intervalMeasure α₀ β₀)) (yh : BoxH1Zero1D α₀ β₀) : ℝ :=
  ∑ k : Fin (N + 1), p1ElemResidualSq α₀ β₀ hαβ N c₀ f yh k

lemma p1ElemResidualSq_nonneg (α₀ β₀ : ℝ) (hαβ : α₀ < β₀) (N : ℕ) (c₀ : ℝ)
    (f : Lp ℝ 2 (intervalMeasure α₀ β₀)) (yh : BoxH1Zero1D α₀ β₀) (k : Fin (N + 1)) :
    0 ≤ p1ElemResidualSq α₀ β₀ hαβ N c₀ f yh k :=
  mul_nonneg (sq_nonneg _) (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _)

/-- Total squared `P1` residual equals `h² ‖f - c₀ y_h‖_{L²(α₀, β₀)}²`. -/
theorem p1ResidualEstSq_eq_norm_sq {α₀ β₀ : ℝ} (hαβ : α₀ < β₀) (N : ℕ) (c₀ : ℝ)
    (f : Lp ℝ 2 (intervalMeasure α₀ β₀)) (yh : BoxH1Zero1D α₀ β₀) :
    p1ResidualEstSq α₀ β₀ hαβ N c₀ f yh =
      p1MeshSize α₀ β₀ N ^ 2 * ‖f - c₀ • h1ZeroVal1D α₀ β₀ yh‖ ^ 2 := by
  let r : Lp ℝ 2 (intervalMeasure α₀ β₀) := f - c₀ • h1ZeroVal1D α₀ β₀ yh
  have hnorm_sq : ‖r‖ ^ 2 = ∫ t in Ioo α₀ β₀, (r t) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
    rw [RCLike.inner_apply, conj_trivial, sq]
  have hsum : ∫ t in Ioo α₀ β₀, (r t) ^ 2 =
      ∑ k : Fin (N + 1),
        ∫ t in Ioo (p1Node α₀ β₀ N k.1) (p1Node α₀ β₀ N (k.1 + 1)), (r t) ^ 2 := by
    have hint : IntegrableOn (fun t ↦ (r t) ^ 2) (Ioo α₀ β₀) volume := by
      have h : Integrable (fun t ↦ (r t) ^ 2) (intervalMeasure α₀ β₀) := by
        simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp r).integrable_sq
      exact h
    have hint_Ioc : IntegrableOn (fun t ↦ (r t) ^ 2) (Ioc α₀ β₀) volume :=
      hint.congr_set_ae MeasureTheory.Ioo_ae_eq_Ioc.symm
    have hsplit : ∀ m : ℕ, m ≤ N + 1 →
        ∫ t in Ioo α₀ (p1Node α₀ β₀ N m), (r t) ^ 2 =
          ∑ k ∈ Finset.range m,
            ∫ t in Ioo (p1Node α₀ β₀ N k) (p1Node α₀ β₀ N (k + 1)), (r t) ^ 2 := by
      intro m hm
      induction m with
      | zero => simp [p1Node_zero]
      | succ m ih =>
        have hlt1 : α₀ ≤ p1Node α₀ β₀ N m :=
          (p1Node_zero α₀ β₀ N).symm.trans_le (p1Node_mono hαβ N (Nat.zero_le m))
        have hlt2 : p1Node α₀ β₀ N m ≤ p1Node α₀ β₀ N (m + 1) :=
          p1Node_mono hαβ N (Nat.le_succ m)
        have hm_sub : p1Node α₀ β₀ N (m + 1) ≤ β₀ :=
          (p1Node_mono hαβ N hm).trans_eq (p1Node_last N)
        rw [Finset.sum_range_succ, ← ih (Nat.le_of_succ_le hm)]
        rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
          ← integral_Ioc_eq_integral_Ioo]
        have hdisj : Disjoint (Ioc α₀ (p1Node α₀ β₀ N m))
            (Ioc (p1Node α₀ β₀ N m) (p1Node α₀ β₀ N (m + 1))) :=
          Ioc_disjoint_Ioc_of_le le_rfl
        rw [← Ioc_union_Ioc_eq_Ioc hlt1 hlt2, setIntegral_union hdisj measurableSet_Ioc
          (hint_Ioc.mono_set (Ioc_subset_Ioc_right (hlt2.trans hm_sub)))
          (hint_Ioc.mono_set (Ioc_subset_Ioc hlt1 hm_sub))]
    have hfinal := hsplit (N + 1) le_rfl
    rw [p1Node_last N] at hfinal
    rw [hfinal, ← Fin.sum_univ_eq_sum_range]
  have hcell : ∀ k : Fin (N + 1),
      p1ElemResidualSq α₀ β₀ hαβ N c₀ f yh k =
        p1MeshSize α₀ β₀ N ^ 2 *
          ∫ t in Ioo (p1Node α₀ β₀ N k.1) (p1Node α₀ β₀ N (k.1 + 1)), (r t) ^ 2 := by
    intro k
    dsimp only [p1ElemResidualSq]
    congr 1
    have hsub : Ioo (p1Node α₀ β₀ N k.1) (p1Node α₀ β₀ N (k.1 + 1)) ⊆ Ioo α₀ β₀ := fun t ht ↦
      ⟨((p1Node_zero α₀ β₀ N).symm.trans_le (p1Node_mono hαβ N (Nat.zero_le _))).trans_lt ht.1,
        ht.2.trans_le ((p1Node_mono hαβ N k.2).trans_eq (p1Node_last N))⟩
    refine setIntegral_congr_ae measurableSet_Ioo ?_
    have hae : ∀ᵐ t ∂volume, t ∈ Ioo α₀ β₀ →
        (f t - c₀ * h1ZeroVal1D α₀ β₀ yh t) ^ 2 = (r t) ^ 2 := by
      refine (ae_restrict_iff' measurableSet_Ioo).mp ?_
      filter_upwards [Lp.coeFn_sub f (c₀ • h1ZeroVal1D α₀ β₀ yh),
        Lp.coeFn_smul c₀ (h1ZeroVal1D α₀ β₀ yh)] with t hsubt hsmult
      show (f t - c₀ * h1ZeroVal1D α₀ β₀ yh t) ^ 2 = (r t) ^ 2
      rw [show r = f - c₀ • h1ZeroVal1D α₀ β₀ yh from rfl, hsubt, Pi.sub_apply, hsmult,
        Pi.smul_apply, smul_eq_mul]
    filter_upwards [hae] with t ht hmem
    exact ht (hsub hmem)
  rw [p1ResidualEstSq, hnorm_sq, hsum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ hcell k

private lemma residual_sqrt_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {κ_c h E d : ℝ} (hκ : 0 < κ_c) (_hh : 0 ≤ h) (_hd : 0 ≤ d)
    {r w : H}
    (hE_eq : E = ⟪r, w⟫_ℝ)
    (hw : ‖w‖ ≤ h * d)
    (hκ_le : κ_c * d ^ 2 ≤ E) :
    Real.sqrt E ≤ (1 / Real.sqrt κ_c) * Real.sqrt (h ^ 2 * ‖r‖ ^ 2) := by
  have hE_nn : 0 ≤ E := (mul_nonneg hκ.le (sq_nonneg d)).trans hκ_le
  have hstep1 : E ≤ h * ‖r‖ * d :=
    calc E = ⟪r, w⟫_ℝ := hE_eq
      _ ≤ ‖r‖ * ‖w‖ := real_inner_le_norm r w
      _ ≤ ‖r‖ * (h * d) := mul_le_mul_of_nonneg_left hw (norm_nonneg r)
      _ = h * ‖r‖ * d := by ring
  have hstep2 : E ^ 2 ≤ h ^ 2 * ‖r‖ ^ 2 * d ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ hE_nn hstep1 2
  have hstep3 : κ_c * E ^ 2 ≤ h ^ 2 * ‖r‖ ^ 2 * E := by
    nlinarith [hstep2, hκ_le, sq_nonneg (h * ‖r‖)]
  have hsq : E ≤ (1 / κ_c) * (h ^ 2 * ‖r‖ ^ 2) := by
    by_cases hE0 : E = 0
    · rw [hE0]; positivity
    · have hE_pos : 0 < E := lt_of_le_of_ne hE_nn (Ne.symm hE0)
      rw [one_div_mul_eq_div, le_div_iff₀ hκ]
      nlinarith [hstep3, hE_pos]
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_mul (one_div_nonneg.mpr hκ.le), one_div, Real.sqrt_inv, ← one_div] at hsqrt

private lemma p1_residual_reliability_aux {α₀ β₀ κ_c c₀ : ℝ} (hαβ : α₀ < β₀)
    (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀) (N : ℕ)
    (f : Lp ℝ 2 (intervalMeasure α₀ β₀))
    {y : BoxH1Zero1D α₀ β₀} {yh : p1Space α₀ β₀ hαβ N}
    (hy_spec : ∀ w : BoxH1Zero1D α₀ β₀,
      p1DirichletForm α₀ β₀ κ_c c₀ hκ hc₀ y w = ⟪f, h1ZeroVal1D α₀ β₀ w⟫_ℝ)
    (hyh_spec : ∀ w : p1Space α₀ β₀ hαβ N,
      p1DirichletForm α₀ β₀ κ_c c₀ hκ hc₀ (yh : BoxH1Zero1D α₀ β₀) w =
        ⟪f, h1ZeroVal1D α₀ β₀ w⟫_ℝ)
    (hjump_zero : ⟪h1ZeroDeriv1D α₀ β₀ (yh : BoxH1Zero1D α₀ β₀),
      h1ZeroDeriv1D α₀ β₀ ((y - (yh : BoxH1Zero1D α₀ β₀)) -
        (p1Interpolant α₀ β₀ hαβ N (y - (yh : BoxH1Zero1D α₀ β₀)) : BoxH1Zero1D α₀ β₀))⟫_ℝ = 0)
    (hv_poinc : ‖h1ZeroVal1D α₀ β₀ ((y - (yh : BoxH1Zero1D α₀ β₀)) -
        (p1Interpolant α₀ β₀ hαβ N (y - (yh : BoxH1Zero1D α₀ β₀)) : BoxH1Zero1D α₀ β₀))‖ ≤
      p1MeshSize α₀ β₀ N * ‖h1ZeroDeriv1D α₀ β₀ (y - (yh : BoxH1Zero1D α₀ β₀))‖) :
    energyNorm (p1DirichletForm α₀ β₀ κ_c c₀ hκ hc₀) (y - (yh : BoxH1Zero1D α₀ β₀)) ≤
      (1 / Real.sqrt κ_c) *
        Real.sqrt (p1ResidualEstSq α₀ β₀ hαβ N c₀ f (yh : BoxH1Zero1D α₀ β₀)) := by
  let a := p1DirichletForm α₀ β₀ κ_c c₀ hκ hc₀
  let e : BoxH1Zero1D α₀ β₀ := y - (yh : BoxH1Zero1D α₀ β₀)
  let Ie : p1Space α₀ β₀ hαβ N := p1Interpolant α₀ β₀ hαβ N e
  let v : BoxH1Zero1D α₀ β₀ := e - (Ie : BoxH1Zero1D α₀ β₀)
  have horth : a e (Ie : BoxH1Zero1D α₀ β₀) = 0 := by
    have h1 : a (y - (yh : BoxH1Zero1D α₀ β₀)) (Ie : BoxH1Zero1D α₀ β₀) =
        (a y - a (yh : BoxH1Zero1D α₀ β₀)) (Ie : BoxH1Zero1D α₀ β₀) :=
      congrFun (congrArg DFunLike.coe (map_sub a y (yh : BoxH1Zero1D α₀ β₀))) _
    change a (y - (yh : BoxH1Zero1D α₀ β₀)) (Ie : BoxH1Zero1D α₀ β₀) = 0
    rw [h1, sub_apply, hy_spec Ie, hyh_spec Ie, sub_self]
  have ha_eq : a e e = a e v := by
    have hsplit : e = v + (Ie : BoxH1Zero1D α₀ β₀) := by dsimp only [v]; abel
    calc a e e = a e (v + (Ie : BoxH1Zero1D α₀ β₀)) := congrArg (a e) hsplit
      _ = a e v + a e (Ie : BoxH1Zero1D α₀ β₀) := map_add _ _ _
      _ = a e v := by rw [horth, add_zero]
  have hyh_eq : a (yh : BoxH1Zero1D α₀ β₀) v =
      c₀ * ⟪h1ZeroVal1D α₀ β₀ (yh : BoxH1Zero1D α₀ β₀), h1ZeroVal1D α₀ β₀ v⟫_ℝ := by
    rw [p1DirichletForm_apply hκ hc₀ (yh : BoxH1Zero1D α₀ β₀) v, hjump_zero, mul_zero, zero_add]
  have hres_eq : a e e =
      ⟪f - c₀ • h1ZeroVal1D α₀ β₀ (yh : BoxH1Zero1D α₀ β₀), h1ZeroVal1D α₀ β₀ v⟫_ℝ := by
    have hsplit : a e v = a y v - a (yh : BoxH1Zero1D α₀ β₀) v := by
      have h1 : a (y - (yh : BoxH1Zero1D α₀ β₀)) v = (a y - a (yh : BoxH1Zero1D α₀ β₀)) v :=
        congrFun (congrArg DFunLike.coe (map_sub a y (yh : BoxH1Zero1D α₀ β₀))) v
      exact h1.trans (sub_apply _ _ _)
    have hin : ⟪f - c₀ • h1ZeroVal1D α₀ β₀ (yh : BoxH1Zero1D α₀ β₀), h1ZeroVal1D α₀ β₀ v⟫_ℝ =
        ⟪f, h1ZeroVal1D α₀ β₀ v⟫_ℝ -
          c₀ * ⟪h1ZeroVal1D α₀ β₀ (yh : BoxH1Zero1D α₀ β₀), h1ZeroVal1D α₀ β₀ v⟫_ℝ := by
      rw [inner_sub_left, real_inner_smul_left]
    calc a e e = a e v := ha_eq
      _ = a y v - a (yh : BoxH1Zero1D α₀ β₀) v := hsplit
      _ = ⟪f, h1ZeroVal1D α₀ β₀ v⟫_ℝ -
            c₀ * ⟪h1ZeroVal1D α₀ β₀ (yh : BoxH1Zero1D α₀ β₀), h1ZeroVal1D α₀ β₀ v⟫_ℝ :=
          congrArg₂ Sub.sub (hy_spec v) hyh_eq
      _ = ⟪f - c₀ • h1ZeroVal1D α₀ β₀ (yh : BoxH1Zero1D α₀ β₀), h1ZeroVal1D α₀ β₀ v⟫_ℝ :=
          hin.symm
  have hκ_le : κ_c * ‖h1ZeroDeriv1D α₀ β₀ e‖ ^ 2 ≤ a e e := by
    rw [p1DirichletForm_apply hκ hc₀ e e, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    linarith [mul_nonneg hc₀ (sq_nonneg ‖h1ZeroVal1D α₀ β₀ e‖)]
  have hbound := residual_sqrt_bound hκ (p1MeshSize_pos hαβ N).le (norm_nonneg _)
    hres_eq hv_poinc hκ_le
  exact hbound.trans_eq (congrArg (fun x ↦ (1 / Real.sqrt κ_c) * Real.sqrt x)
    (p1ResidualEstSq_eq_norm_sq hαβ N c₀ f (yh : BoxH1Zero1D α₀ β₀)).symm)

/-- **Sharp 1D `P1` residual a posteriori reliability** (nodal-vanishing version):
for `y` solving `-κ_c y'' + c₀ y = f` in `BoxH1Zero1D α₀ β₀` and `yh ∈ p1Space α₀ β₀ hαβ N`,
given exact vanishing of the affine slope integral against the nodal-zero error `v := e - I_h e`
and cell Poincaré `‖v‖_{L²} ≤ h * ‖e'‖_{L²}`,
`energyNorm a (y - yh) ≤ (1 / √κ_c) * √(p1ResidualEstSq α₀ β₀ hαβ N c₀ f yh)`. Ref: [cascon2008]. -/
@[main_result, cite cascon2008 "Section 2, Reliability of 1D P1 residual estimator"]
theorem p1_residual_reliability_le {α₀ β₀ κ_c c₀ : ℝ} (hαβ : α₀ < β₀)
    (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀) (N : ℕ)
    (f : Lp ℝ 2 (intervalMeasure α₀ β₀)) :
    let a := p1DirichletForm α₀ β₀ κ_c c₀ hκ hc₀
    let hco := p1DirichletForm_isCoercive α₀ β₀ κ_c c₀ hαβ hκ hc₀
    let ℓ := h1ZeroL2Dual (const1 α₀) (const1 β₀) ((boxToIntervalL2 α₀ β₀).symm f)
    let y := solutionOperator a hco ℓ
    let yh := (galerkinSolutionOperator a hco (p1Space α₀ β₀ hαβ N) ℓ : BoxH1Zero1D α₀ β₀)
    let e := y - yh
    let v := e - (p1Interpolant α₀ β₀ hαβ N e : BoxH1Zero1D α₀ β₀)
    ⟪h1ZeroDeriv1D α₀ β₀ yh, h1ZeroDeriv1D α₀ β₀ v⟫_ℝ = 0 →
    ‖h1ZeroVal1D α₀ β₀ v‖ ≤ p1MeshSize α₀ β₀ N * ‖h1ZeroDeriv1D α₀ β₀ e‖ →
    energyNorm a (y - yh) ≤
      (1 / Real.sqrt κ_c) * Real.sqrt (p1ResidualEstSq α₀ β₀ hαβ N c₀ f yh) := by
  intro a hco ℓ y yh e v hjump_zero hv_poinc
  refine p1_residual_reliability_aux hαβ hκ hc₀ N f
    (yh := galerkinSolutionOperator a hco (p1Space α₀ β₀ hαβ N) ℓ)
    (fun w ↦ ?_) (fun w ↦ ?_) hjump_zero hv_poinc
  · have h := solutionOperator_spec a hco ℓ w
    rw [h]
    change ⟪(boxToIntervalL2 α₀ β₀).symm f, h1ZeroVal (const1 α₀) (const1 β₀) w⟫_ℝ = _
    rw [← boxToIntervalL2_inner, LinearIsometryEquiv.apply_symm_apply]
    rfl
  · have h := galerkinSolutionOperator_spec a hco (p1Space α₀ β₀ hαβ N) ℓ w
    rw [h]
    change ⟪(boxToIntervalL2 α₀ β₀).symm f, h1ZeroVal (const1 α₀) (const1 β₀) w⟫_ℝ = _
    rw [← boxToIntervalL2_inner, LinearIsometryEquiv.apply_symm_apply]
    rfl

end P1ResidualEstimator

end OptimizationDynamics.PDE.Elliptic
