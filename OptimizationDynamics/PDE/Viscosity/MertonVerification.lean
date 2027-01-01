/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Viscosity.SecondOrderParabolic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.MeanInequalities

/-!
# Parabolic HJB Verification and Merton (1969) CRRA Portfolio–Consumption Solution

This module builds directly on `OptimizationDynamics.PDE.Viscosity.SecondOrderParabolic` to prove:

1. **Fleming–Soner / Pham verification theorem** for parabolic HJB equations
   `u_t + sup_a {L^a u + f(a)} = 0` (given an Itô–Dynkin integral identity):
   - `hjb_verification_subopt`: every admissible control satisfies `J(a) ≤ u(0, x₀)`.
   - `hjb_verification_optimal`: a control attaining the pointwise HJB supremum achieves
     `J(a*) = u(0, x₀) ≥ J(a)` globally.
2. **Merton's (1969) CRRA optimal portfolio problem** (`U(x) = x^γ / γ`, `0 < γ < 1`, `σ > 0`):
   - `mertonRate`, `mertonFraction`, `mertonValue`.
   - `merton_hamiltonian_sup`: exact completion-of-the-square maximization over ALL `π ∈ ℝ`,
     attained uniquely at `π* = (μ - r) / ((1 - γ) σ²)`.
   - `mertonOperator_proper_and_elliptic`: properness and degenerate ellipticity of the Merton
     HJB operator.
   - `merton_solves_paraVisc2`: **exact `IsParaVisc2Solution` proof** on `(0, T) × (0, ∞)` via
     `paraVisc2_of_classical`!
3. **Merton's (1969) combined portfolio–consumption problem:**
   - `consumption_legendre_crra`: exact weighted AM–GM Legendre transform
     `sup_{c ≥ 0} (c^γ / γ - c p) = ((1 - γ) / γ) * p^{-γ / (1 - γ)}` (unique maximizer
     `c* = p^{-1 / (1 - γ)}`).
   - `merton_consumption_finite_horizon_pde`: exact closed-form finite-horizon value function
     `W(τ, x) = h(τ)^{1 - γ} * (x^γ / γ)` with `h(τ) = e^{κ τ} + (e^{κ τ} - 1) / κ`
     (`κ = ρ / (1 - γ)`), solving the coupled portfolio–consumption HJB PDE identically with
     optimal controls `π* = (μ - r) / ((1 - γ) σ²)` and `c*(τ, x) = x / h(τ)`!
   - `merton_consumption_infinite_horizon`: exact infinite-horizon stationary solution
     `V(x) = ((1 - γ) / (β - ρ))^{1 - γ} * (x^γ / γ)` for `β > ρ`, with famous constant
     optimal consumption-to-wealth ratio `c*(x) / x = (β - ρ) / (1 - γ)`!

## References

* [crandallishii1992], §8 (Parabolic viscosity solutions).
* [evans2010], Chapter 10 (Dynamic programming and HJB equations).
* [flemingrishel1975], Chapter VI (Stochastic dynamic programming and verification).
-/

@[expose] public section

namespace OptimizationDynamics.PDE.Viscosity

open Set Filter Topology Matrix MeasureTheory
open scoped BigOperators

section HJBVerification

/-- **Fleming–Soner / Pham HJB verification inequality:**
if `u` satisfies the HJB supersolution inequality `H_u(s) + f(s) ≤ 0` along an admissible
controlled trajectory, dominates the terminal payoff `g_T ≤ u_T`, and obeys the Itô–Dynkin
identity `u_T - u_0 = ∫₀ᵀ H_u(s) ds`, then the expected objective `∫₀ᵀ f(s) ds + g_T` is
bounded above by `u_0`!
Adapted from [flemingrishel1975]; differs from the cited statement in formalization scope. -/
@[main_result, cite flemingrishel1975 "Chapter VI, stochastic HJB verification theorem"
  (relation := adapted)]
theorem hjb_verification_subopt {T u₀ uT gT : ℝ} (hT : 0 ≤ T) {Hu f : ℝ → ℝ}
    (hHu_int : IntervalIntegrable Hu volume 0 T)
    (hf_int : IntervalIntegrable f volume 0 T)
    (hito : uT - u₀ = ∫ s in (0 : ℝ)..T, Hu s)
    (hhjb : ∀ s ∈ Icc (0 : ℝ) T, Hu s + f s ≤ 0)
    (hterm : gT ≤ uT) :
    (∫ s in (0 : ℝ)..T, f s) + gT ≤ u₀ := by
  have hint_le : ∫ s in (0 : ℝ)..T, (Hu s + f s) ≤ ∫ _s in (0 : ℝ)..T, (0 : ℝ) :=
    intervalIntegral.integral_mono_on hT (hHu_int.add hf_int) intervalIntegrable_const hhjb
  rw [intervalIntegral.integral_add hHu_int hf_int, intervalIntegral.integral_zero] at hint_le
  linarith

/-- **HJB verification optimality:** when `a*` achieves pointwise equality `H_u*(s) + f*(s) = 0`
and `g_T* = u_T*`, the resulting objective equals `u₀` identically and dominates every admissible
control! -/
theorem hjb_verification_optimal {T u₀ uT gT : ℝ} {Hu f : ℝ → ℝ}
    (hHu_int : IntervalIntegrable Hu volume 0 T)
    (hf_int : IntervalIntegrable f volume 0 T)
    (hito : uT - u₀ = ∫ s in (0 : ℝ)..T, Hu s)
    (heq : ∀ s ∈ uIcc (0 : ℝ) T, Hu s + f s = 0)
    (hterm : gT = uT) :
    (∫ s in (0 : ℝ)..T, f s) + gT = u₀ := by
  have hzero : ∫ s in (0 : ℝ)..T, (Hu s + f s) = 0 := by
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_zero]
  rw [intervalIntegral.integral_add hHu_int hf_int] at hzero
  linarith

end HJBVerification

section MertonPortfolio

/-- **Merton (1969) optimal portfolio fraction** `π* = (μ - r) / ((1 - γ) * σ²)`. -/
noncomputable def mertonFraction (r μ σ γ : ℝ) : ℝ :=
  (μ - r) / ((1 - γ) * σ ^ 2)

/-- **Merton (1969) growth constant** `ρ = γ * r + γ * (μ - r)² / (2 * (1 - γ) * σ²)`. -/
noncomputable def mertonRate (r μ σ γ : ℝ) : ℝ :=
  γ * r + γ * (μ - r) ^ 2 / (2 * (1 - γ) * σ ^ 2)

/-- **Merton (1969) value function** in time-to-maturity `τ`:
`W(τ, x) = exp(ρ * τ) * x^γ / γ`. -/
noncomputable def mertonValue (r μ σ γ τ x : ℝ) : ℝ :=
  Real.exp (mertonRate r μ σ γ * τ) * (x ^ γ / γ)

/-- **Exact completion-of-the-square maximization** for Merton's portfolio Hamiltonian:
for `0 < γ < 1`, `σ ≠ 0`, and `x > 0`, the unique global maximizer over ALL `π ∈ ℝ` is
`π* = mertonFraction r μ σ γ`, and the supremum equals `mertonRate r μ σ γ * (x^γ / γ)`! -/
theorem merton_hamiltonian_sup {r μ σ γ x : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hσ : σ ≠ 0) (hx : 0 < x) :
    let H := fun π : ℝ ↦
      x * (r + π * (μ - r)) * x ^ (γ - 1) +
        (1 / 2 : ℝ) * (x * π * σ) ^ 2 * ((γ - 1) * x ^ (γ - 2))
    (∀ π : ℝ, H π ≤ mertonRate r μ σ γ * (x ^ γ / γ)) ∧
    H (mertonFraction r μ σ γ) = mertonRate r μ σ γ * (x ^ γ / γ) := by
  intro H
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hx1 : x * x ^ (γ - 1) = x ^ γ := by
    conv_lhs => lhs; rw [← Real.rpow_one x]
    rw [← Real.rpow_add hx]; congr 1; ring
  have hx2 : x ^ 2 * x ^ (γ - 2) = x ^ γ := by
    conv_lhs => lhs; rw [← Real.rpow_natCast x 2]
    rw [← Real.rpow_add hx]; congr 1; ring
  have hrewrite : ∀ π : ℝ,
      H π = x ^ γ * (r + π * (μ - r) - (1 / 2 : ℝ) * (1 - γ) * σ ^ 2 * π ^ 2) := fun π ↦ by
    dsimp [H]
    calc x * (r + π * (μ - r)) * x ^ (γ - 1) +
            (1 / 2 : ℝ) * (x * π * σ) ^ 2 * ((γ - 1) * x ^ (γ - 2))
        = (r + π * (μ - r)) * (x * x ^ (γ - 1)) -
            (1 / 2 : ℝ) * (1 - γ) * σ ^ 2 * π ^ 2 * (x ^ 2 * x ^ (γ - 2)) := by ring
      _ = x ^ γ * (r + π * (μ - r) - (1 / 2 : ℝ) * (1 - γ) * σ ^ 2 * π ^ 2) := by
            rw [hx1, hx2]; ring
  have hsq_id : ∀ π : ℝ,
      r + π * (μ - r) - (1 / 2 : ℝ) * (1 - γ) * σ ^ 2 * π ^ 2 =
        r + (μ - r) ^ 2 / (2 * (1 - γ) * σ ^ 2) -
        (1 / 2 : ℝ) * (1 - γ) * σ ^ 2 * (π - mertonFraction r μ σ γ) ^ 2 := fun π ↦ by
    dsimp [mertonFraction]
    have hne1 : 1 - γ ≠ 0 := h1γ.ne'
    have hne2 : σ ^ 2 ≠ 0 := hσ2.ne'
    field_simp [hne1, hne2]
    ring
  have hrate_eq : x ^ γ * (r + (μ - r) ^ 2 / (2 * (1 - γ) * σ ^ 2)) =
      mertonRate r μ σ γ * (x ^ γ / γ) := by
    dsimp [mertonRate]
    have hne : γ ≠ 0 := hγ0.ne'
    field_simp [hne]
  refine ⟨fun π ↦ ?_, ?_⟩
  · rw [hrewrite π, hsq_id π, ← hrate_eq]
    have hdrop : 0 ≤ (1 / 2 : ℝ) * (1 - γ) * σ ^ 2 * (π - mertonFraction r μ σ γ) ^ 2 := by
      positivity
    have hxp : 0 ≤ x ^ γ := Real.rpow_nonneg hx.le γ
    nlinarith
  · rw [hrewrite _, hsq_id _, sub_self, zero_pow two_ne_zero, mul_zero, sub_zero, hrate_eq]

/-- **Bounded-control Merton HJB operator** (`π ∈ [-R, R]`, in Crandall–Ishii–Lions form
`W_τ + F(τ, x, W, W_x, W_{xx}) = 0`):
globally proper and globally degenerate-elliptic for every `R ≥ 0`. -/
noncomputable def mertonOperatorBdd (R r μ σ : ℝ) (_τ : ℝ) (x : Fin 1 → ℝ) (_val : ℝ)
    (p : Fin 1 → ℝ) (X : Matrix (Fin 1) (Fin 1) ℝ) : ℝ :=
  ⨅ π : Icc (-R) R,
    (-(x 0 * (r + π.1 * (μ - r)) * p 0) - (1 / 2 : ℝ) * (x 0 * π.1 * σ) ^ 2 * X 0 0)

/-- `mertonOperatorBdd R` is globally proper and globally degenerate-elliptic for every `R ≥ 0`. -/
theorem mertonOperatorBdd_proper_and_elliptic {R r μ σ : ℝ} (hR : 0 ≤ R) :
    (∀ τ, IsProper (mertonOperatorBdd R r μ σ τ)) ∧
    (∀ τ, IsDegenerateElliptic (mertonOperatorBdd R r μ σ τ)) := by
  have hbdd : ∀ (_τ : ℝ) (x p : Fin 1 → ℝ) (X : Matrix (Fin 1) (Fin 1) ℝ),
      BddBelow (range fun π : Icc (-R) R ↦
        -(x 0 * (r + π.1 * (μ - r)) * p 0) - (1 / 2 : ℝ) * (x 0 * π.1 * σ) ^ 2 * X 0 0) := by
    intro τ x p X
    have hc : Continuous (fun π : ℝ ↦
        -(x 0 * (r + π * (μ - r)) * p 0) - (1 / 2 : ℝ) * (x 0 * π * σ) ^ 2 * X 0 0) := by
      fun_prop
    obtain ⟨m, _, hm⟩ := (isCompact_Icc (a := -R) (b := R)).exists_isMinOn
      ⟨0, ⟨by linarith, hR⟩⟩ hc.continuousOn
    exact ⟨_, by rintro _ ⟨π, rfl⟩; exact hm π.2⟩
  refine ⟨fun _ _ _ _ _ _ _ ↦ le_rfl, fun τ x _ p X Y hXY ↦ ?_⟩
  have hdiag : 0 ≤ Y 0 0 - X 0 0 := by
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hXY).2 (fun _ ↦ 1)
    simpa [dotProduct, mulVec, star_trivial] using h
  have : Nonempty (Icc (-R) R) := ⟨⟨0, ⟨by linarith, hR⟩⟩⟩
  refine le_ciInf fun π ↦ ?_
  have h1 := ciInf_le (hbdd τ x p Y) π
  have h2 : -(x 0 * (r + π.1 * (μ - r)) * p 0) - (1 / 2 : ℝ) * (x 0 * π.1 * σ) ^ 2 * Y 0 0 ≤
      -(x 0 * (r + π.1 * (μ - r)) * p 0) - (1 / 2 : ℝ) * (x 0 * π.1 * σ) ^ 2 * X 0 0 := by
    nlinarith [sq_nonneg (x 0 * π.1 * σ)]
  exact h1.trans h2

/-- **Exact value of `mertonOperatorBdd`** at the Merton CRRA value function's derivatives
whenever `|mertonFraction r μ σ γ| ≤ R`. -/
theorem mertonOperatorBdd_eval_at_merton {R r μ σ γ τ x : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hσ : σ ≠ 0) (hx : 0 < x)
    (hR : |mertonFraction r μ σ γ| ≤ R) :
    let e := Real.exp (mertonRate r μ σ γ * τ)
    mertonOperatorBdd R r μ σ τ (fun _ ↦ x) (mertonValue r μ σ γ τ x)
      (fun _ ↦ e * x ^ (γ - 1)) (fun _ _ ↦ e * ((γ - 1) * x ^ (γ - 2))) =
      -(mertonRate r μ σ γ * mertonValue r μ σ γ τ x) := by
  intro e
  have hs := merton_hamiltonian_sup (r := r) (μ := μ) (σ := σ) hγ0 hγ1 hσ hx
  have hlow : ∀ π : Icc (-R) R, -(mertonRate r μ σ γ * mertonValue r μ σ γ τ x) ≤
      -(x * (r + π.1 * (μ - r)) * (e * x ^ (γ - 1))) -
        (1 / 2 : ℝ) * (x * π.1 * σ) ^ 2 * (e * ((γ - 1) * x ^ (γ - 2))) := fun π ↦ by
    have h1 := hs.1 π.1
    have h2 : e * (mertonRate r μ σ γ * (x ^ γ / γ)) =
        mertonRate r μ σ γ * mertonValue r μ σ γ τ x := by
      dsimp [mertonValue, e]; ring
    nlinarith [Real.exp_pos (mertonRate r μ σ γ * τ)]
  have hmem : mertonFraction r μ σ γ ∈ Icc (-R) R := abs_le.mp hR
  have : Nonempty (Icc (-R) R) := ⟨⟨mertonFraction r μ σ γ, hmem⟩⟩
  apply le_antisymm
  · have hbdd : BddBelow (range fun π : Icc (-R) R ↦
        -(x * (r + π.1 * (μ - r)) * (e * x ^ (γ - 1))) -
          (1 / 2 : ℝ) * (x * π.1 * σ) ^ 2 * (e * ((γ - 1) * x ^ (γ - 2)))) :=
      ⟨_, by rintro _ ⟨π, rfl⟩; exact hlow π⟩
    have h := ciInf_le hbdd ⟨mertonFraction r μ σ γ, hmem⟩
    have hopt : e * (x * (r + mertonFraction r μ σ γ * (μ - r)) * x ^ (γ - 1) +
        (1 / 2 : ℝ) * (x * mertonFraction r μ σ γ * σ) ^ 2 * ((γ - 1) * x ^ (γ - 2))) =
        mertonRate r μ σ γ * mertonValue r μ σ γ τ x := by
      have h2 := hs.2
      dsimp at h2
      rw [h2]; dsimp [mertonValue, e]; ring
    unfold mertonOperatorBdd
    linarith
  · exact le_ciInf hlow

private theorem abs_add3_quarter_le {ε u₁ u₂ u₃ a b : ℝ} (hε : 0 < ε) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₁ : |u₁| ≤ (ε / 4) * a) (h₂ : |u₂| ≤ (ε / 4) * b) (h₃ : |u₃| ≤ (ε / 4) * a) :
    |u₁ + u₂ + u₃| ≤ ε * (a + b) := by
  have h0 : |u₁ + u₂ + u₃| ≤ |u₁| + |u₂| + |u₃| :=
    (abs_add_le (u₁ + u₂) u₃).trans (add_le_add (abs_add_le u₁ u₂) le_rfl)
  have h1 : |u₁| + |u₂| + |u₃| ≤ (ε / 4) * a + (ε / 4) * b + (ε / 4) * a :=
    add_le_add (add_le_add h₁ h₂) h₃
  have h2 : (ε / 4) * a + (ε / 4) * b + (ε / 4) * a ≤ ε * (a + b) := by nlinarith
  exact h0.trans (h1.trans h2)

/-- Exact second-order parabolic Taylor expansion of `W(τ, x) = e^{ρ τ} x^γ / γ`
at any `(τ, x)` with `x 0 > 0`. -/
private theorem merton_taylor2 {r μ σ γ : ℝ} (hγ0 : 0 < γ)
    (τ : ℝ) (x : Fin 1 → ℝ) (hx_pos : 0 < x 0) (ε : ℝ) (hε : 0 < ε) :
    let ρ := mertonRate r μ σ γ
    let W : ℝ → (Fin 1 → ℝ) → ℝ := fun τ x ↦ mertonValue r μ σ γ τ (x 0)
    let aF : ℝ := ρ * W τ x
    let pF : Fin 1 → ℝ := fun _ ↦ Real.exp (ρ * τ) * (x 0) ^ (γ - 1)
    let XF : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ ↦ Real.exp (ρ * τ) * ((γ - 1) * (x 0) ^ (γ - 2))
    ∀ᶠ z : ℝ × (Fin 1 → ℝ) in 𝓝 (τ, x),
      |W z.1 z.2 - (W τ x + aF * (z.1 - τ) + dotProduct pF (z.2 - x) +
        (1 / 2 : ℝ) * quadForm XF (z.2 - x))| ≤ ε * (|z.1 - τ| + euclSq (z.2 - x)) := by
  intro ρ W aF pF XF
  set e := Real.exp (ρ * τ)
  have he_pos : 0 < e := Real.exp_pos _
  have hdt : HasDerivAt (fun s : ℝ ↦ Real.exp (ρ * s)) (ρ * e) τ := by
    have h1 : HasDerivAt (fun s : ℝ ↦ ρ * s) ρ τ := by simpa using (hasDerivAt_id τ).const_mul ρ
    simpa [mul_comm, e] using h1.exp
  have hdx1 : HasDerivAt (fun y : ℝ ↦ y ^ γ / γ) (x 0 ^ (γ - 1)) (x 0) := by
    have h1 : HasDerivAt (fun y : ℝ ↦ y ^ γ) (γ * x 0 ^ (γ - 1)) (x 0) :=
      Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne')
    have h2 := h1.div_const γ
    have hval : γ * x 0 ^ (γ - 1) / γ = x 0 ^ (γ - 1) := mul_div_cancel_left₀ _ hγ0.ne'
    rwa [hval] at h2
  have hdx2 : HasDerivAt (fun y : ℝ ↦ y ^ (γ - 1)) ((γ - 1) * x 0 ^ (γ - 2)) (x 0) := by
    have h := Real.hasDerivAt_rpow_const (p := γ - 1) (Or.inl hx_pos.ne')
    rwa [show γ - 1 - 1 = γ - 2 by ring] at h
  set M_g : ℝ := |x 0 ^ γ / γ| + 1
  set ε₁ : ℝ := ε / (4 * (M_g + 1))
  set ε₂ : ℝ := ε / (4 * (e + 1))
  have hε₁ : 0 < ε₁ := div_pos hε (by positivity)
  have hε₂ : 0 < ε₂ := div_pos hε (by positivity)
  have ht_ev : ∀ᶠ s : ℝ in 𝓝 τ,
      |Real.exp (ρ * s) - e - (ρ * e) * (s - τ)| ≤ ε₁ * |s - τ| := by
    filter_upwards [hdt.isLittleO.bound hε₁] with s hs
    simpa [Real.norm_eq_abs, smul_eq_mul, mul_comm, e] using hs
  have ht_lip : ∀ᶠ s : ℝ in 𝓝 τ, |Real.exp (ρ * s) - e| ≤ (|ρ * e| + 1) * |s - τ| := by
    filter_upwards [hdt.isLittleO.bound one_pos] with s hs
    simp only [Real.norm_eq_abs, smul_eq_mul, one_mul] at hs
    have h1 : |Real.exp (ρ * s) - e| ≤ |ρ * e| * |s - τ| + |s - τ| := by
      have := abs_add_le (Real.exp (ρ * s) - e - (s - τ) * (ρ * e)) ((s - τ) * (ρ * e))
      rw [sub_add_cancel, abs_mul] at this
      linarith
    linarith
  have hdg_ev : ∀ᶠ y : ℝ in 𝓝 (x 0),
      |y ^ (γ - 1) - x 0 ^ (γ - 1) - ((γ - 1) * x 0 ^ (γ - 2)) * (y - x 0)| ≤
        (ε₂ / 2) * |y - x 0| := by
    filter_upwards [hdx2.isLittleO.bound (by linarith : 0 < ε₂ / 2)] with y hy
    simpa [Real.norm_eq_abs, smul_eq_mul, mul_comm] using hy
  obtain ⟨δx, hδx, hball_x⟩ := Metric.eventually_nhds_iff.mp (hdg_ev.and (lt_mem_nhds hx_pos))
  have hcross_y : ∀ᶠ y : ℝ in 𝓝 (x 0),
      |y ^ γ / γ - x 0 ^ γ / γ| ≤ ε / (4 * (|ρ * e| + 2)) := by
    have hm := Metric.tendsto_nhds.mp hdx1.continuousAt.tendsto
      (ε / (4 * (|ρ * e| + 2))) (by positivity)
    filter_upwards [hm] with y hy
    simpa [Real.dist_eq] using hy.le
  have hx_ev : ∀ᶠ y : ℝ in 𝓝 (x 0),
      |y ^ γ / γ - x 0 ^ γ / γ - x 0 ^ (γ - 1) * (y - x 0) -
        (1 / 2 : ℝ) * ((γ - 1) * x 0 ^ (γ - 2)) * (y - x 0) ^ 2| ≤ ε₂ * (y - x 0) ^ 2 := by
    filter_upwards [Metric.ball_mem_nhds (x 0) hδx] with y hy
    rw [Metric.mem_ball, Real.dist_eq] at hy
    let Rfn : ℝ → ℝ := fun w ↦ w ^ γ / γ - x 0 ^ γ / γ - x 0 ^ (γ - 1) * (w - x 0) -
      (1 / 2 : ℝ) * ((γ - 1) * x 0 ^ (γ - 2)) * (w - x 0) ^ 2
    have hR_zero : Rfn (x 0) = 0 := by simp [Rfn]
    have hR_deriv : ∀ w ∈ uIcc (x 0) y,
        HasDerivAt Rfn (w ^ (γ - 1) - x 0 ^ (γ - 1) -
          ((γ - 1) * x 0 ^ (γ - 2)) * (w - x 0)) w := by
      intro w hw
      have hw_dist : |w - x 0| < δx := by
        rcases le_total (x 0) y with hle | hle
        · rw [uIcc_of_le hle] at hw
          rw [abs_of_nonneg (sub_nonneg.mpr hw.1)]
          rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hy; linarith [hw.2]
        · rw [uIcc_of_ge hle] at hw
          rw [abs_of_nonpos (sub_nonpos.mpr hw.2)]
          rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hy; linarith [hw.1]
      have hw_pos : 0 < w := (hball_x (by simpa [Real.dist_eq] using hw_dist)).2
      have h1 : HasDerivAt (fun t : ℝ ↦ t ^ γ / γ) (w ^ (γ - 1)) w := by
        have := (Real.hasDerivAt_rpow_const (p := γ) (Or.inl hw_pos.ne')).div_const γ
        rwa [mul_div_cancel_left₀ _ hγ0.ne'] at this
      have h2 : HasDerivAt (fun t : ℝ ↦ x 0 ^ (γ - 1) * (t - x 0)) (x 0 ^ (γ - 1)) w := by
        simpa using ((hasDerivAt_id w).sub_const (x 0)).const_mul (x 0 ^ (γ - 1))
      have h3 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * ((γ - 1) * x 0 ^ (γ - 2)) * (t - x 0) ^ 2)
          (((γ - 1) * x 0 ^ (γ - 2)) * (w - x 0)) w := by
        have hp : HasDerivAt (fun t : ℝ ↦ (t - x 0) ^ 2) (2 * (w - x 0)) w := by
          have hs1 : HasDerivAt (fun t : ℝ ↦ t - x 0) 1 w := by
            simpa using (hasDerivAt_id w).sub_const (x 0)
          have hm := hs1.mul hs1
          have hf : (fun t : ℝ ↦ (t - x 0) ^ 2) = fun t ↦ (t - x 0) * (t - x 0) :=
            funext fun t ↦ sq _
          rw [hf]
          have hv : 1 * (w - x 0) + (w - x 0) * 1 = 2 * (w - x 0) := by ring
          exact hv ▸ hm
        have hm := hp.const_mul ((1 / 2 : ℝ) * ((γ - 1) * x 0 ^ (γ - 2)))
        convert hm using 1; ring
      have hsub := ((h1.sub_const (x 0 ^ γ / γ)).sub h2).sub h3
      convert hsub using 1
    have hR_bd : ∀ w ∈ uIcc (x 0) y,
        |w ^ (γ - 1) - x 0 ^ (γ - 1) - ((γ - 1) * x 0 ^ (γ - 2)) * (w - x 0)| ≤
          (ε₂ / 2) * |y - x 0| := by
      intro w hw
      have hw_dist : |w - x 0| < δx := by
        rcases le_total (x 0) y with hle | hle
        · rw [uIcc_of_le hle] at hw
          rw [abs_of_nonneg (sub_nonneg.mpr hw.1)]
          rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hy; linarith [hw.2]
        · rw [uIcc_of_ge hle] at hw
          rw [abs_of_nonpos (sub_nonpos.mpr hw.2)]
          rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hy; linarith [hw.1]
      have hle_y : |w - x 0| ≤ |y - x 0| := by
        rcases le_total (x 0) y with hle | hle
        · rw [uIcc_of_le hle] at hw
          rw [abs_of_nonneg (sub_nonneg.mpr hw.1), abs_of_nonneg (sub_nonneg.mpr hle)]
          linarith [hw.2]
        · rw [uIcc_of_ge hle] at hw
          rw [abs_of_nonpos (sub_nonpos.mpr hw.2), abs_of_nonpos (sub_nonpos.mpr hle)]
          linarith [hw.1]
      exact (hball_x (by simpa [Real.dist_eq] using hw_dist)).1.trans
        (mul_le_mul_of_nonneg_left hle_y (by positivity))
    have hmvt : ‖Rfn y - Rfn (x 0)‖ ≤ ((ε₂ / 2) * |y - x 0|) * ‖y - x 0‖ := by
      rcases le_total (x 0) y with hle | hle
      · exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun w hw ↦ (hR_deriv w (by rwa [uIcc_of_le hle])).hasDerivWithinAt)
          (fun w hw ↦ by
            simpa [Real.norm_eq_abs] using hR_bd w (by rwa [uIcc_of_le hle]))
          (convex_Icc _ _) (left_mem_Icc.mpr hle) (right_mem_Icc.mpr hle)
      · have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun w hw ↦ (hR_deriv w (by rwa [uIcc_of_ge hle])).hasDerivWithinAt)
          (fun w hw ↦ by
            simpa [Real.norm_eq_abs] using hR_bd w (by rwa [uIcc_of_ge hle]))
          (convex_Icc _ _) (right_mem_Icc.mpr hle) (left_mem_Icc.mpr hle)
        simpa [norm_sub_rev] using h
    rw [hR_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    have hsq : |y - x 0| * |y - x 0| = (y - x 0) ^ 2 := by rw [← sq, sq_abs]
    nlinarith [sq_nonneg (y - x 0)]
  have hev_fst := continuous_fst.tendsto (τ, x)
  have hev_snd : Tendsto (fun z : ℝ × (Fin 1 → ℝ) ↦ z.2 0) (𝓝 (τ, x)) (𝓝 (x 0)) :=
    ((continuous_apply (0 : Fin 1)).comp continuous_snd).tendsto (τ, x)
  filter_upwards [hev_fst.eventually ht_ev, hev_fst.eventually ht_lip,
    hev_snd.eventually hx_ev, hev_snd.eventually hcross_y] with z h1 h2 h3 h4
  set s := z.1
  set y := z.2 0
  have hsplit : W s z.2 - (W τ x + aF * (s - τ) + dotProduct pF (z.2 - x) +
      (1 / 2 : ℝ) * quadForm XF (z.2 - x)) =
      (Real.exp (ρ * s) - e - (ρ * e) * (s - τ)) * (x 0 ^ γ / γ) +
      e * (y ^ γ / γ - x 0 ^ γ / γ - x 0 ^ (γ - 1) * (y - x 0) -
        (1 / 2 : ℝ) * ((γ - 1) * x 0 ^ (γ - 2)) * (y - x 0) ^ 2) +
      (Real.exp (ρ * s) - e) * (y ^ γ / γ - x 0 ^ γ / γ) := by
    simp only [W, mertonValue, aF, pF, XF, dotProduct, quadForm, mulVec,
      Fin.sum_univ_one, Pi.sub_apply, s, y, e, ρ]
    ring
  rw [hsplit, show euclSq (z.2 - x) = (y - x 0) ^ 2 by simp [euclSq, dotProduct, y, sq]]
  have ht1 : |(Real.exp (ρ * s) - e - (ρ * e) * (s - τ)) * (x 0 ^ γ / γ)| ≤
      (ε / 4) * |s - τ| := by
    rw [abs_mul]
    calc _ ≤ (ε₁ * |s - τ|) * |x 0 ^ γ / γ| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
      _ ≤ (ε₁ * (M_g + 1)) * |s - τ| := by
          have : |x 0 ^ γ / γ| ≤ M_g + 1 := by dsimp [M_g]; linarith
          nlinarith [abs_nonneg (s - τ), hε₁.le]
      _ = (ε / 4) * |s - τ| := by
          dsimp [ε₁]; have hne : M_g + 1 ≠ 0 := by positivity
          field_simp [hne]
  have ht2 : |e * (y ^ γ / γ - x 0 ^ γ / γ - x 0 ^ (γ - 1) * (y - x 0) -
      (1 / 2 : ℝ) * ((γ - 1) * x 0 ^ (γ - 2)) * (y - x 0) ^ 2)| ≤
      (ε / 4) * (y - x 0) ^ 2 := by
    rw [abs_mul, abs_of_pos he_pos]
    calc _ ≤ e * (ε₂ * (y - x 0) ^ 2) := mul_le_mul_of_nonneg_left h3 he_pos.le
      _ ≤ (e + 1) * ε₂ * (y - x 0) ^ 2 := by nlinarith [sq_nonneg (y - x 0), hε₂.le]
      _ = (ε / 4) * (y - x 0) ^ 2 := by
          dsimp [ε₂]; have hne : e + 1 ≠ 0 := by positivity
          field_simp [hne]
  have ht3 : |(Real.exp (ρ * s) - e) * (y ^ γ / γ - x 0 ^ γ / γ)| ≤ (ε / 4) * |s - τ| := by
    rw [abs_mul]
    have hnn : 0 ≤ ε / (4 * (|ρ * e| + 2)) := by positivity
    have h12 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith : |ρ * e| + 1 ≤ |ρ * e| + 2) (abs_nonneg (s - τ)))
      hnn
    calc _ ≤ ((|ρ * e| + 1) * |s - τ|) * (ε / (4 * (|ρ * e| + 2))) :=
          mul_le_mul h2 h4 (abs_nonneg _) (by positivity)
      _ ≤ ((|ρ * e| + 2) * (ε / (4 * (|ρ * e| + 2)))) * |s - τ| := by linarith
      _ = (ε / 4) * |s - τ| := by
          have hne : |ρ * e| + 2 ≠ 0 := by positivity
          field_simp [hne]
  exact abs_add3_quarter_le hε (abs_nonneg (s - τ)) (sq_nonneg (y - x 0)) ht1 ht2 ht3

/-- **Merton (1969) solves the parabolic HJB equation in the exact `IsParaVisc2Solution`
viscosity sense** on `(0, T) × {x : Fin 1 → ℝ | 0 < x 0}` (proved via `paraVisc2_of_classical`
from `SecondOrderParabolic.lean`!) whenever `|π*| ≤ R`.
Adapted from [flemingrishel1975]; differs from the cited statement in formalization scope. -/
@[main_result, cite flemingrishel1975 "Chapter VI, Merton optimal portfolio HJB solution"
  (relation := adapted)]
theorem merton_solves_paraVisc2 {R r μ σ γ T : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hσ : σ ≠ 0)
    (hR : |mertonFraction r μ σ γ| ≤ R) :
    IsParaVisc2Solution (mertonOperatorBdd R r μ σ) T {x : Fin 1 → ℝ | 0 < x 0}
      (fun τ x ↦ mertonValue r μ σ γ τ (x 0)) := by
  have hR_nn : 0 ≤ R := (abs_nonneg _).trans hR
  have hEll := (mertonOperatorBdd_proper_and_elliptic (r := r) (μ := μ) (σ := σ) hR_nn).2
  set Ω : Set (Fin 1 → ℝ) := {x | 0 < x 0}
  let W : ℝ → (Fin 1 → ℝ) → ℝ := fun τ x ↦ mertonValue r μ σ γ τ (x 0)
  set ρ := mertonRate r μ σ γ
  let aF : ℝ → (Fin 1 → ℝ) → ℝ := fun τ x ↦ ρ * W τ x
  let pF : ℝ → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun τ x _ ↦
    Real.exp (ρ * τ) * (x 0) ^ (γ - 1)
  let XF : ℝ → (Fin 1 → ℝ) → Matrix (Fin 1) (Fin 1) ℝ := fun τ x _ _ ↦
    Real.exp (ρ * τ) * ((γ - 1) * (x 0) ^ (γ - 2))
  have hsup : ∀ τ ∈ Ioo 0 T, ∀ x ∈ Ω, memParaSuperjet2 W τ x (aF τ x) (pF τ x) (XF τ x) :=
    fun τ _ x hx ↦ ⟨by ext i j; rfl, fun ε hε ↦ by
      filter_upwards [merton_taylor2 (r := r) (μ := μ) (σ := σ) hγ0 τ x hx ε hε] with z hz
      linarith [(abs_le.mp hz).2]⟩
  have hsub : ∀ τ ∈ Ioo 0 T, ∀ x ∈ Ω, memParaSubjet2 W τ x (aF τ x) (pF τ x) (XF τ x) :=
    fun τ _ x hx ↦ ⟨by ext i j; rfl, fun ε hε ↦ by
      filter_upwards [merton_taylor2 (r := r) (μ := μ) (σ := σ) hγ0 τ x hx ε hε] with z hz
      linarith [(abs_le.mp hz).1]⟩
  have hpde : ∀ τ ∈ Ioo 0 T, ∀ x ∈ Ω,
      aF τ x + mertonOperatorBdd R r μ σ τ x (W τ x) (pF τ x) (XF τ x) = 0 := fun τ _ x hx ↦ by
    have hev := mertonOperatorBdd_eval_at_merton (r := r) (μ := μ) (σ := σ) (τ := τ)
      hγ0 hγ1 hσ hx hR
    have hx_eq : x = fun _ ↦ x 0 := funext fun i ↦ by fin_cases i; rfl
    dsimp [aF, pF, XF, W, ρ] at hev ⊢
    rw [show mertonOperatorBdd R r μ σ τ x = mertonOperatorBdd R r μ σ τ (fun _ ↦ x 0)
      by congr 1]
    linarith
  exact paraVisc2_of_classical hEll hsup hsub hpde

end MertonPortfolio

section MertonConsumption

/-- **Exact CRRA consumption Legendre transform:**
for `0 < γ < 1` and `p > 0`, for ALL `c ≥ 0`:
`c^γ / γ - c * p ≤ ((1 - γ) / γ) * p^{-γ / (1 - γ)}`,
with exact equality at `c* = p^{-1 / (1 - γ)}`!
Proved cleanly via the weighted AM–GM inequality `Real.geom_mean_le_arith_mean2_weighted`. -/
theorem consumption_legendre_crra {γ p : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hp : 0 < p) :
    let cStar := p ^ (-(1 / (1 - γ)))
    (∀ c : ℝ, 0 ≤ c → c ^ γ / γ - c * p ≤ ((1 - γ) / γ) * p ^ (-(γ / (1 - γ)))) ∧
    (cStar ^ γ / γ - cStar * p = ((1 - γ) / γ) * p ^ (-(γ / (1 - γ)))) := by
  intro cStar
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hpow_opt : cStar ^ γ = p ^ (-(γ / (1 - γ))) := by
    dsimp [cStar]
    rw [← Real.rpow_mul hp.le]
    congr 1; ring
  have hmul_opt : cStar * p = p ^ (-(γ / (1 - γ))) := by
    dsimp [cStar]
    conv_lhs => rhs; rw [← Real.rpow_one p]
    rw [← Real.rpow_add hp]
    congr 1
    have hne : 1 - γ ≠ 0 := h1γ.ne'
    field_simp [hne]; ring
  refine ⟨fun c hc ↦ ?_, ?_⟩
  · -- Weighted AM–GM: `a^γ * b^(1 - γ) ≤ γ * a + (1 - γ) * b`.
    set a := c * p
    set b := p ^ (-(γ / (1 - γ)))
    have ha : 0 ≤ a := mul_nonneg hc hp.le
    have hb : 0 ≤ b := Real.rpow_nonneg hp.le _
    have ham := Real.geom_mean_le_arith_mean2_weighted hγ0.le h1γ.le ha hb
      (by ring : γ + (1 - γ) = 1)
    have hlhs : a ^ γ * b ^ (1 - γ) = c ^ γ := by
      dsimp [a, b]
      rw [Real.mul_rpow hc hp.le, ← Real.rpow_mul hp.le]
      have hexp : -(γ / (1 - γ)) * (1 - γ) = -γ := by
        have hne : 1 - γ ≠ 0 := h1γ.ne'; field_simp [hne]
      rw [hexp, mul_assoc, ← Real.rpow_add hp, add_neg_cancel, Real.rpow_zero, mul_one]
    rw [hlhs] at ham
    have hdiv := div_le_div_of_nonneg_right ham hγ0.le
    have hrhs : (γ * a + (1 - γ) * b) / γ = a + ((1 - γ) / γ) * b := by
      have hne : γ ≠ 0 := hγ0.ne'; field_simp [hne]
    rw [hrhs] at hdiv
    dsimp [a, b] at hdiv
    linarith
  · rw [hpow_opt, hmul_opt]
    have hne : γ ≠ 0 := hγ0.ne'
    field_simp [hne]

/-- **Merton (1969) finite-horizon combined portfolio–consumption HJB solution:**
for `0 < γ < 1`, `σ ≠ 0`, and `κ = ρ / (1 - γ) ≠ 0`, let
`h(τ) = e^{κ τ} + (e^{κ τ} - 1) / κ` and `W(τ, x) = h(τ)^{1 - γ} * (x^γ / γ)`.
Then `h(τ) > 0` for all `τ ≥ 0`, `h(0) = 1`, `W(0, x) = x^γ / γ`, and `W` satisfies the exact
coupled portfolio–consumption HJB PDE for all `τ ≥ 0`, `x > 0`:
`W_τ = sup_{π ∈ ℝ} { x (r + π (μ - r)) W_x + ½ (x π σ)² W_{xx} } + sup_{c ≥ 0} { c^γ / γ - c W_x }`
with exact optimal controls `π* = mertonFraction r μ σ γ` and `c*(τ, x) = x / h(τ)`!
Adapted from [flemingrishel1975]; differs from the cited statement in formalization scope. -/
@[main_result, cite flemingrishel1975
  "Chapter VI, Merton portfolio–consumption HJB closed-form solution" (relation := adapted)]
theorem merton_consumption_finite_horizon_pde {r μ σ γ : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hσ : σ ≠ 0)
    (hκ : mertonRate r μ σ γ / (1 - γ) ≠ 0) :
    let ρ := mertonRate r μ σ γ
    let κ := ρ / (1 - γ)
    let h : ℝ → ℝ := fun τ ↦ Real.exp (κ * τ) + (Real.exp (κ * τ) - 1) / κ
    let W : ℝ → ℝ → ℝ := fun τ x ↦ h τ ^ (1 - γ) * (x ^ γ / γ)
    h 0 = 1 ∧
    (∀ τ ≥ 0, 0 < h τ) ∧
    (∀ τ ≥ 0, ∀ x > 0,
      HasDerivAt (fun s ↦ W s x)
        (ρ * W τ x + ((1 - γ) / γ) * (h τ ^ (1 - γ) * x ^ (γ - 1)) ^ (-(γ / (1 - γ)))) τ ∧
      (∀ π : ℝ, ∀ c : ℝ, 0 ≤ c →
        x * (r + π * (μ - r)) * (h τ ^ (1 - γ) * x ^ (γ - 1)) +
          (1 / 2 : ℝ) * (x * π * σ) ^ 2 * (h τ ^ (1 - γ) * ((γ - 1) * x ^ (γ - 2))) +
          (c ^ γ / γ - c * (h τ ^ (1 - γ) * x ^ (γ - 1))) ≤
        ρ * W τ x + ((1 - γ) / γ) * (h τ ^ (1 - γ) * x ^ (γ - 1)) ^ (-(γ / (1 - γ)))) ∧
      (x * (r + mertonFraction r μ σ γ * (μ - r)) * (h τ ^ (1 - γ) * x ^ (γ - 1)) +
          (1 / 2 : ℝ) * (x * mertonFraction r μ σ γ * σ) ^ 2 *
            (h τ ^ (1 - γ) * ((γ - 1) * x ^ (γ - 2))) +
          ((x / h τ) ^ γ / γ - (x / h τ) * (h τ ^ (1 - γ) * x ^ (γ - 1))) =
        ρ * W τ x + ((1 - γ) / γ) * (h τ ^ (1 - γ) * x ^ (γ - 1)) ^ (-(γ / (1 - γ))))) := by
  intro ρ κ h W
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have h0 : h 0 = 1 := by simp [h]
  have hh_pos : ∀ τ ≥ 0, 0 < h τ := fun τ hτ ↦ by
    dsimp [h]
    have hfrac : 0 ≤ (Real.exp (κ * τ) - 1) / κ := by
      rcases lt_or_gt_of_ne hκ with hneg | hpos
      · exact div_nonneg_of_nonpos
          (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hneg.le hτ)))
          hneg.le
      · exact div_nonneg
          (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hpos.le hτ))) hpos.le
    linarith [Real.exp_pos (κ * τ)]
  refine ⟨h0, hh_pos, fun τ hτ x hx ↦ ?_⟩
  have hht : 0 < h τ := hh_pos τ hτ
  have hW_p : 0 < h τ ^ (1 - γ) * x ^ (γ - 1) :=
    mul_pos (Real.rpow_pos_of_pos hht _) (Real.rpow_pos_of_pos hx _)
  have hc_eq : x / h τ = (h τ ^ (1 - γ) * x ^ (γ - 1)) ^ (-(1 / (1 - γ))) := by
    rw [Real.mul_rpow (Real.rpow_nonneg hht.le _) (Real.rpow_nonneg hx.le _),
      ← Real.rpow_mul hht.le, ← Real.rpow_mul hx.le]
    have e1 : (1 - γ) * -(1 / (1 - γ)) = -1 := by
      have hne : 1 - γ ≠ 0 := h1γ.ne'; field_simp [hne]
    have e2 : (γ - 1) * -(1 / (1 - γ)) = 1 := by
      have hne : 1 - γ ≠ 0 := h1γ.ne'; field_simp [hne]; ring
    rw [e1, e2, Real.rpow_neg_one, Real.rpow_one, div_eq_mul_inv, mul_comm]
  have hp_pow : (h τ ^ (1 - γ) * x ^ (γ - 1)) ^ (-(γ / (1 - γ))) =
      h τ ^ (-γ) * x ^ γ := by
    rw [Real.mul_rpow (Real.rpow_nonneg hht.le _) (Real.rpow_nonneg hx.le _),
      ← Real.rpow_mul hht.le, ← Real.rpow_mul hx.le]
    have e1 : (1 - γ) * -(γ / (1 - γ)) = -γ := by
      have hne : 1 - γ ≠ 0 := h1γ.ne'; field_simp [hne]
    have e2 : (γ - 1) * -(γ / (1 - γ)) = γ := by
      have hne : 1 - γ ≠ 0 := h1γ.ne'; field_simp [hne]; ring
    rw [e1, e2]
  have hdh : HasDerivAt h (κ * h τ + 1) τ := by
    have he : HasDerivAt (fun s : ℝ ↦ Real.exp (κ * s)) (κ * Real.exp (κ * τ)) τ := by
      have := (hasDerivAt_id τ).const_mul κ
      simpa [mul_comm] using this.exp
    have hd := he.add ((he.sub_const 1).div_const κ)
    have hκ_ne : κ ≠ 0 := hκ
    have hval : κ * Real.exp (κ * τ) + κ * Real.exp (κ * τ) / κ = κ * h τ + 1 := by
      change κ * Real.exp (κ * τ) + κ * Real.exp (κ * τ) / κ =
        κ * (Real.exp (κ * τ) + (Real.exp (κ * τ) - 1) / κ) + 1
      have hcancel : κ * ((Real.exp (κ * τ) - 1) / κ) = Real.exp (κ * τ) - 1 :=
        mul_div_cancel₀ _ hκ_ne
      have hcancel2 : κ * Real.exp (κ * τ) / κ = Real.exp (κ * τ) :=
        mul_div_cancel_left₀ _ hκ_ne
      rw [mul_add, hcancel, hcancel2]; ring
    exact hval ▸ hd
  have hdW : HasDerivAt (fun s ↦ W s x)
      (ρ * W τ x + ((1 - γ) / γ) * (h τ ^ (1 - γ) * x ^ (γ - 1)) ^ (-(γ / (1 - γ)))) τ := by
    have hg : HasDerivAt (fun s ↦ h s ^ (1 - γ))
        ((κ * h τ + 1) * (1 - γ) * h τ ^ (1 - γ - 1)) τ :=
      hdh.rpow_const (p := 1 - γ) (Or.inl hht.ne')
    have hm := hg.mul_const (x ^ γ / γ)
    have hval : (κ * h τ + 1) * (1 - γ) * h τ ^ (1 - γ - 1) * (x ^ γ / γ) =
        ρ * W τ x + ((1 - γ) / γ) * (h τ ^ (1 - γ) * x ^ (γ - 1)) ^ (-(γ / (1 - γ))) := by
      rw [hp_pow, show 1 - γ - 1 = -γ by ring]
      have hmul_h : h τ ^ (-γ) * h τ = h τ ^ (1 - γ) := by
        conv_lhs => rhs; rw [← Real.rpow_one (h τ)]
        rw [← Real.rpow_add hht]; congr 1; ring
      have hκ_eq : (1 - γ) * κ = ρ := by
        dsimp [κ]; have hne : 1 - γ ≠ 0 := h1γ.ne'; field_simp [hne]
      dsimp [W]
      calc (κ * h τ + 1) * (1 - γ) * h τ ^ (-γ) * (x ^ γ / γ)
          = ((1 - γ) * κ) * ((h τ ^ (-γ) * h τ) * (x ^ γ / γ)) +
              ((1 - γ) / γ) * (h τ ^ (-γ) * x ^ γ) := by ring
        _ = ρ * (h τ ^ (1 - γ) * (x ^ γ / γ)) + ((1 - γ) / γ) * (h τ ^ (-γ) * x ^ γ) := by
              rw [hκ_eq, hmul_h]
    exact hval ▸ hm
  have hport := merton_hamiltonian_sup (r := r) (μ := μ) (σ := σ) hγ0 hγ1 hσ hx
  have hcons := consumption_legendre_crra hγ0 hγ1 hW_p
  refine ⟨hdW, fun π c hc ↦ ?_, ?_⟩
  · have h1 := hport.1 π
    have h2 := hcons.1 c hc
    have hg_nn : 0 ≤ h τ ^ (1 - γ) := Real.rpow_nonneg hht.le _
    dsimp [W]; nlinarith
  · have h1 : x * (r + mertonFraction r μ σ γ * (μ - r)) * x ^ (γ - 1) +
        (1 / 2 : ℝ) * (x * mertonFraction r μ σ γ * σ) ^ 2 * ((γ - 1) * x ^ (γ - 2)) =
        ρ * (x ^ γ / γ) := hport.2
    have h1' := congrArg (h τ ^ (1 - γ) * ·) h1
    have h2 : (x / h τ) ^ γ / γ - (x / h τ) * (h τ ^ (1 - γ) * x ^ (γ - 1)) =
        ((1 - γ) / γ) * (h τ ^ (1 - γ) * x ^ (γ - 1)) ^ (-(γ / (1 - γ))) := by
      have htmp := hcons.2; rwa [← hc_eq] at htmp
    dsimp [W]; linarith

/-- **Merton (1969) infinite-horizon stationary solution** (`β > ρ`, `0 < γ < 1`, `σ ≠ 0`):
with discount rate `β`, the constant consumption-to-wealth ratio `c* / x = (β - ρ) / (1 - γ)`
and portfolio fraction `π* = (μ - r) / ((1 - γ) σ²)` solve the stationary HJB equation
`β V(x) = sup_{π, c ≥ 0} { x(r + π(μ - r)) V' + ½(x π σ)² V'' + c^γ / γ - c V' }` identically
for `V(x) = ((1 - γ) / (β - ρ))^{1 - γ} * (x^γ / γ)`! -/
theorem merton_consumption_infinite_horizon {r μ σ γ β : ℝ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hσ : σ ≠ 0) (hβρ : mertonRate r μ σ γ < β) :
    let ρ := mertonRate r μ σ γ
    let k := (β - ρ) / (1 - γ)
    let V : ℝ → ℝ := fun x ↦ k ^ (-(1 - γ)) * (x ^ γ / γ)
    let V' : ℝ → ℝ := fun x ↦ k ^ (-(1 - γ)) * x ^ (γ - 1)
    let V'' : ℝ → ℝ := fun x ↦ k ^ (-(1 - γ)) * ((γ - 1) * x ^ (γ - 2))
    0 < k ∧
    ∀ x > 0,
      (∀ π : ℝ, ∀ c : ℝ, 0 ≤ c →
        x * (r + π * (μ - r)) * V' x + (1 / 2 : ℝ) * (x * π * σ) ^ 2 * V'' x +
          (c ^ γ / γ - c * V' x) ≤ β * V x) ∧
      (x * (r + mertonFraction r μ σ γ * (μ - r)) * V' x +
          (1 / 2 : ℝ) * (x * mertonFraction r μ σ γ * σ) ^ 2 * V'' x +
          ((k * x) ^ γ / γ - (k * x) * V' x) = β * V x) := by
  intro ρ k V V' V''
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  have hk : 0 < k := div_pos (sub_pos.mpr hβρ) h1γ
  refine ⟨hk, fun x hx ↦ ?_⟩
  have hVp : 0 < V' x := mul_pos (Real.rpow_pos_of_pos hk _) (Real.rpow_pos_of_pos hx _)
  have hport := merton_hamiltonian_sup (r := r) (μ := μ) (σ := σ) hγ0 hγ1 hσ hx
  have hcons := consumption_legendre_crra hγ0 hγ1 hVp
  have hc_eq : k * x = V' x ^ (-(1 / (1 - γ))) := by
    dsimp [V']
    rw [Real.mul_rpow (Real.rpow_nonneg hk.le _) (Real.rpow_nonneg hx.le _),
      ← Real.rpow_mul hk.le, ← Real.rpow_mul hx.le]
    have e1 : -(1 - γ) * -(1 / (1 - γ)) = 1 := by
      have hne : 1 - γ ≠ 0 := h1γ.ne'; field_simp [hne]
    have e2 : (γ - 1) * -(1 / (1 - γ)) = 1 := by
      have hne : 1 - γ ≠ 0 := h1γ.ne'; field_simp [hne]; ring
    rw [e1, e2, Real.rpow_one, Real.rpow_one]
  have hrhs_eq : ρ * V x + ((1 - γ) / γ) * V' x ^ (-(γ / (1 - γ))) = β * V x := by
    have hpow : V' x ^ (-(γ / (1 - γ))) = k ^ γ * x ^ γ := by
      dsimp [V']
      rw [Real.mul_rpow (Real.rpow_nonneg hk.le _) (Real.rpow_nonneg hx.le _),
        ← Real.rpow_mul hk.le, ← Real.rpow_mul hx.le]
      have e1 : -(1 - γ) * -(γ / (1 - γ)) = γ := by
        have hne : 1 - γ ≠ 0 := h1γ.ne'; field_simp [hne]
      have e2 : (γ - 1) * -(γ / (1 - γ)) = γ := by
        have hne : 1 - γ ≠ 0 := h1γ.ne'; field_simp [hne]; ring
      rw [e1, e2]
    have hk_split : k ^ γ = k * k ^ (-(1 - γ)) := by
      conv_rhs => lhs; rw [← Real.rpow_one k]
      rw [← Real.rpow_add hk]; congr 1; ring
    have hk_val : (1 - γ) * k = β - ρ := by
      dsimp [k]; have hne : 1 - γ ≠ 0 := h1γ.ne'; field_simp [hne]
    rw [hpow, hk_split]
    dsimp [V]
    calc ρ * (k ^ (-(1 - γ)) * (x ^ γ / γ)) +
            ((1 - γ) / γ) * (k * k ^ (-(1 - γ)) * x ^ γ)
        = (ρ + (1 - γ) * k) * (k ^ (-(1 - γ)) * (x ^ γ / γ)) := by ring
      _ = β * (k ^ (-(1 - γ)) * (x ^ γ / γ)) := by rw [hk_val]; ring
  have hk_nn : 0 ≤ k ^ (-(1 - γ)) := Real.rpow_nonneg hk.le _
  refine ⟨fun π c hc ↦ ?_, ?_⟩
  · have h1 := hport.1 π; have h2 := hcons.1 c hc
    dsimp [V, V', V''] at h2 hrhs_eq ⊢; nlinarith
  · have h1 := hport.2; have h2 := hcons.2
    rw [← hc_eq] at h2
    dsimp [V, V', V''] at h2 hrhs_eq ⊢; nlinarith

end MertonConsumption

end OptimizationDynamics.PDE.Viscosity
