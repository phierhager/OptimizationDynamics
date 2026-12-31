/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.ParametricIntegral
import OptimizationDynamics.Meta.Provenance

/-!
# 3D Navier–Stokes & Euler: Vorticity Stretching, Helicity, BKM & Prodi–Serrin Closure

Unconditional 3D vector-calculus and PDE regularity theory on `Vec3 := Fin 3 → ℝ` and
`𝕋³ = [0, L]³`:

1. **Exact 3D vorticity calculus (`ω = ∇ × u`) & Lamb form**:
   - `div3_curl3_eq_zero`: exact `div(∇ × u) = 0` via Schwarz symmetry of `D²u`.
   - `curl3_grad3_eq_zero`: exact `∇ × (∇p) = 0` via Schwarz symmetry of `D²p`.
   - `lamb_identity_3d`: exact **`(u · ∇) u = ω × u + ½ ∇(‖u‖²)`** for all differentiable `u`.
   - `vorticity_stretching_2d_vanishes`: for any planar field `(u₀(x₀, x₁), u₁(x₀, x₁), 0)`,
     **`(ω · ∇) u ≡ 0`** identically (explaining the 2D vs. 3D regularity gap!).
2. **Exact 3D enstrophy stretching bound**:
   - `enstrophy_stretching_cauchy_schwarz`: exact **`|⟨(ω · ∇) u, ω⟩| ≤ ‖∇u‖_F * ‖ω‖²`**!
3. **Scalar Grönwall & Prodi–Serrin exponent/Young helpers**:
   - `bkm_single_exp_gronwall`: from `E'(s) ≤ C M(s) E(s)`, proves **`E t ≤ E 0 * exp(C ∫₀ᵗ M)`**.
   - `bkm_double_exp_bound`: from `E' ≤ C W (e + E) log(e + E)`, proves
     `e + E t ≤ (e + E 0) ^ exp(C ∫₀ᵗ W)`.
   - `prodi_serrin_exponent_identities`: exact `2 / p + 3 / q = 1` for `p = 2 q / (q - 3)`.
   - `prodi_serrin_young_absorb`: weighted Young absorption giving
     `C₀ U_q E^{(q-3)/(2q)} D^{(q+3)/(2q)} ≤ (ν / 2) D + C_{ν,q} U_q^p E`.
4. **3D Periodic Integration by Parts & Energy/Enstrophy PDE Identities on `𝕋³ = [0, L]³`**:
   - `torusIntegral3_partial3_eq_zero`, `torusIntegral3_div3_eq_zero`, `torusIntegral3_ibp`,
     `torusIntegral3_lap3_dot_eq_neg_grad`.
   - `ns3d_energy_identity_torus`: exact Leray energy equality
     `d/dt E_kin = -ν ∫ |∇u|²` and `E_kin(t) + ν ∫₀ᵗ ∫ |∇u|² = E_kin(0)`.
   - `ns3d_enstrophy_eq_half_dissipation_torus`: exact `∫ |∇ × u|² = ∫ |∇u|²` for div-free `u`.
   - `ns3d_enstrophy_identity_torus`: exact `d/dt E_enst = ∫ ((ω · ∇) u) · ω - ν ∫ |∇ω|²`.
5. **Unconditional 3D Sobolev `H¹(𝕋³) ↪ L⁶(𝕋³)`, Gagliardo–Nirenberg, BKM & Prodi–Serrin**:
   - `torus_sobolev_l6_scalar`: `‖f‖_{L⁶(𝕋³)} ≤ L⁻¹ ‖f‖_{L²(𝕋³)} + 4 ‖∇f‖_{L²(𝕋³)}`
     (proved via 3D Loomis–Whitney!).
   - `torus_gagliardo_nirenberg_vec`: exact `L^r` (`r = 2q/(q-2)`) interpolation for all `q > 3`.
   - `bkm_enstrophy_bound_torus`: **unconditional 3D Euler/NS BKM enstrophy bound** from the PDE:
     `E_enst(t) ≤ E_enst(0) * exp(2 ∫₀ᵗ W(s) ds)` for any continuous `W(s) ≥ ‖ω(s, x)‖`.
   - `prodi_serrin_enstrophy_bound_torus`: **unconditional 3D NS Prodi–Serrin (`2/p + 3/q = 1`,
     `q > 3`) `H¹` regularity & higher-dissipation closure** derived directly from the 3D NS PDE!

## References
* Existing keys in `docs/references.bib`: `temam1997`, `evans2010`, `brezis2011`.
  (Note: Beale–Kato–Majda 1984, Prodi 1959, and Serrin 1962 are not in `docs/references.bib`.)
-/

@[expose] public section

set_option linter.style.longFile 3200

open Filter MeasureTheory Set Topology

namespace OptimizationDynamics.PDE.Parabolic.ProdiSerrin3DNS

/-! ### Part 1: 3D Vector Calculus, Curl–Div Identities & Lamb Form -/

/-- Three-dimensional Euclidean vector space `ℝ³`. -/
abbrev Vec3 := Fin 3 → ℝ

/-- 3D Euclidean dot product. -/
def dot3 (a b : Vec3) : ℝ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2

/-- 3D squared Euclidean norm `‖a‖² = a₀² + a₁² + a₂²`. -/
def normSq3 (a : Vec3) : ℝ := dot3 a a

/-- 3D cross product `a × b`. -/
def cross3 (a b : Vec3) : Vec3 :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- Partial derivative `∂_i f(x)` along the `i`-th standard basis vector. -/
noncomputable def partial3 (i : Fin 3) (f : Vec3 → ℝ) (x : Vec3) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

/-- 3D gradient `∇f(x)`. -/
noncomputable def grad3 (f : Vec3 → ℝ) (x : Vec3) : Vec3 :=
  fun i ↦ partial3 i f x

/-- 3D divergence `∇ · u(x)`. -/
noncomputable def div3 (u : Vec3 → Vec3) (x : Vec3) : ℝ :=
  partial3 0 (fun y ↦ u y 0) x + partial3 1 (fun y ↦ u y 1) x + partial3 2 (fun y ↦ u y 2) x

/-- 3D curl (vorticity) `∇ × u(x)`. -/
noncomputable def curl3 (u : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  ![partial3 1 (fun y ↦ u y 2) x - partial3 2 (fun y ↦ u y 1) x,
    partial3 2 (fun y ↦ u y 0) x - partial3 0 (fun y ↦ u y 2) x,
    partial3 0 (fun y ↦ u y 1) x - partial3 1 (fun y ↦ u y 0) x]

/-- Directional convective derivative `(a · ∇) u(x)`. -/
noncomputable def convect3 (a : Vec3) (u : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  fun k ↦ a 0 * partial3 0 (fun y ↦ u y k) x +
    a 1 * partial3 1 (fun y ↦ u y k) x +
    a 2 * partial3 2 (fun y ↦ u y k) x

private lemma partial3_sub {i : Fin 3} {f g : Vec3 → ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partial3 i (fun y ↦ f y - g y) x = partial3 i f x - partial3 i g x := by
  unfold partial3
  have : fderiv ℝ (fun y ↦ f y - g y) x = fderiv ℝ f x - fderiv ℝ g x := fderiv_sub hf hg
  rw [this, sub_apply]

private lemma partial3_comm {i j : Fin 3} {f : Vec3 → ℝ} {x : Vec3}
    (hf : ContDiffAt ℝ 2 f x) :
    partial3 i (partial3 j f) x = partial3 j (partial3 i f) x := by
  have hsymm := hf.isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ 2)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h1 : partial3 i (partial3 j f) x =
      fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1) := by
    unfold partial3
    have hcomp := ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).hasFDerivAt.comp x
      hdiff.hasFDerivAt).fderiv
    change (fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))) ∘ fderiv ℝ f) x)
      (Pi.single i 1) = _
    rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  have h2 : partial3 j (partial3 i f) x =
      fderiv ℝ (fderiv ℝ f) x (Pi.single j 1) (Pi.single i 1) := by
    unfold partial3
    have hcomp := ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).hasFDerivAt.comp x
      hdiff.hasFDerivAt).fderiv
    change (fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))) ∘ fderiv ℝ f) x)
      (Pi.single j 1) = _
    rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  rw [h1, h2]
  exact hsymm.eq (Pi.single i 1) (Pi.single j 1)

private lemma diffAt_partial3 {j : Fin 3} {f : Vec3 → ℝ} {x : Vec3}
    (hf : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (partial3 j f) x := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).differentiableAt.comp x hdiff)

/-- **Exact 3D identity `div(∇ × u) = 0`** (via Schwarz symmetry of `D²u`)! -/
@[main_result, cite temam1997 "Chapter I (Divergence-free vorticity)"]
theorem div3_curl3_eq_zero {u : Vec3 → Vec3} {x : Vec3}
    (hu : ∀ k : Fin 3, ContDiffAt ℝ 2 (fun y ↦ u y k) x) :
    div3 (curl3 u) x = 0 := by
  unfold div3 curl3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [partial3_sub (diffAt_partial3 (hu 2)) (diffAt_partial3 (hu 1)),
      partial3_sub (diffAt_partial3 (hu 0)) (diffAt_partial3 (hu 2)),
      partial3_sub (diffAt_partial3 (hu 1)) (diffAt_partial3 (hu 0)),
      partial3_comm (i := 0) (j := 1) (hu 2),
      partial3_comm (i := 0) (j := 2) (hu 1),
      partial3_comm (i := 1) (j := 2) (hu 0)]
  ring

/-- **Exact 3D identity `∇ × (∇p) = 0`** (via Schwarz symmetry of `D²p`)! -/
@[main_result, cite temam1997 "Chapter I (Irrotational gradient field)"]
theorem curl3_grad3_eq_zero {p : Vec3 → ℝ} {x : Vec3} (hp : ContDiffAt ℝ 2 p x) :
    curl3 (grad3 p) x = 0 := by
  ext i; fin_cases i
  · simp [curl3, grad3, partial3_comm (i := 1) (j := 2) hp]
  · simp [curl3, grad3, partial3_comm (i := 2) (j := 0) hp]
  · simp [curl3, grad3, partial3_comm (i := 0) (j := 1) hp]

/-- **Exact 3D Lamb vector-calculus identity**:
**`(u · ∇) u = (∇ × u) × u + ½ ∇(‖u‖²)`** for ALL differentiable `u : ℝ³ → ℝ³`! -/
@[main_result, cite temam1997 "Chapter I (Lamb form of 3D advection)"]
theorem lamb_identity_3d {u : Vec3 → Vec3} {x : Vec3}
    (hu : ∀ k : Fin 3, DifferentiableAt ℝ (fun y ↦ u y k) x) :
    ∀ k : Fin 3,
      convect3 (u x) u x k =
        cross3 (curl3 u x) (u x) k + (1 / 2 : ℝ) * grad3 (fun y ↦ normSq3 (u y)) x k := by
  have hsq : ∀ i : Fin 3,
      partial3 i (fun y ↦ normSq3 (u y)) x =
        2 * (u x 0 * partial3 i (fun y ↦ u y 0) x +
             u x 1 * partial3 i (fun y ↦ u y 1) x +
             u x 2 * partial3 i (fun y ↦ u y 2) x) := fun i ↦ by
    unfold partial3 normSq3 dot3
    have h0 := (hu 0).hasFDerivAt.mul (hu 0).hasFDerivAt
    have h1 := (hu 1).hasFDerivAt.mul (hu 1).hasFDerivAt
    have h2 := (hu 2).hasFDerivAt.mul (hu 2).hasFDerivAt
    have hsum := ((h0.add h1).add h2).fderiv
    change (fderiv ℝ (fun y ↦ u y 0 * u y 0 + u y 1 * u y 1 + u y 2 * u y 2) x)
      (Pi.single i 1) = _
    rw [show (fun y ↦ u y 0 * u y 0 + u y 1 * u y 1 + u y 2 * u y 2) =
      (((fun y ↦ u y 0) * fun y ↦ u y 0) + ((fun y ↦ u y 1) * fun y ↦ u y 1)) +
      ((fun y ↦ u y 2) * fun y ↦ u y 2) from rfl, hsum]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  intro k; fin_cases k <;>
    simp only [convect3, cross3, curl3, grad3, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hsq] <;> ring

/-- **Why 2D Euler has global regularity while 3D stretches vorticity**:
for ANY planar vector field `u(x) = (u₀(x₀, x₁), u₁(x₀, x₁), 0)` independent of `x₂`,
the vorticity is purely vertical (`ω₀ = ω₁ = 0`) and the vortex-stretching term
**`(ω · ∇) u ≡ 0` vanishes identically**! -/
theorem vorticity_stretching_2d_vanishes {u : Vec3 → Vec3} {x : Vec3}
    (hu2 : ∀ y, u y 2 = 0)
    (hdz : ∀ k : Fin 3, partial3 2 (fun y ↦ u y k) x = 0) :
    curl3 u x 0 = 0 ∧ curl3 u x 1 = 0 ∧ convect3 (curl3 u x) u x = 0 := by
  have hp2 : partial3 1 (fun y ↦ u y 2) x = 0 := by
    simp [partial3, hu2]
  have hp0 : partial3 0 (fun y ↦ u y 2) x = 0 := by
    simp [partial3, hu2]
  have hω0 : curl3 u x 0 = 0 := by
    simp [curl3, hp2, hdz 1]
  have hω1 : curl3 u x 1 = 0 := by
    simp [curl3, hp0, hdz 0]
  refine ⟨hω0, hω1, ?_⟩
  ext k; simp [convect3, hω0, hω1, hdz k]

/-! ### Part 2: 3D Helicity Conservation Identity & Enstrophy Stretching Bound -/

/-- **Exact Cauchy–Schwarz enstrophy stretching bound on `ℝ³`**:
`|⟨(ω · ∇) u, ω⟩| ≤ ‖∇u‖_F * ‖ω‖²` (for ANY velocity gradient matrix `J : Fin 3 → Fin 3 → ℝ`)! -/
@[main_result, cite temam1997 "Chapter II (3D enstrophy stretching estimate)"]
theorem enstrophy_stretching_cauchy_schwarz (J : Fin 3 → Fin 3 → ℝ) (ω : Vec3) :
    let Jω : Vec3 := fun k ↦ ω 0 * J k 0 + ω 1 * J k 1 + ω 2 * J k 2
    let frobSq : ℝ := ∑ k : Fin 3, ∑ j : Fin 3, J k j ^ 2
    |dot3 Jω ω| ≤ Real.sqrt frobSq * normSq3 ω := by
  intro Jω frobSq
  have hcs_row : ∀ k : Fin 3, Jω k ^ 2 ≤ (J k 0 ^ 2 + J k 1 ^ 2 + J k 2 ^ 2) * normSq3 ω := by
    intro k; dsimp [Jω, normSq3, dot3]
    have h01 := sq_nonneg (ω 0 * J k 1 - ω 1 * J k 0)
    have h02 := sq_nonneg (ω 0 * J k 2 - ω 2 * J k 0)
    have h12 := sq_nonneg (ω 1 * J k 2 - ω 2 * J k 1)
    nlinarith
  have hJω_sq : normSq3 Jω ≤ frobSq * normSq3 ω := by
    have hf : frobSq = (J 0 0 ^ 2 + J 0 1 ^ 2 + J 0 2 ^ 2) +
        (J 1 0 ^ 2 + J 1 1 ^ 2 + J 1 2 ^ 2) +
        (J 2 0 ^ 2 + J 2 1 ^ 2 + J 2 2 ^ 2) := by
      dsimp [frobSq]; simp [Fin.sum_univ_three]
    rw [hf]; dsimp [normSq3, dot3]
    have h0 := hcs_row 0; have h1 := hcs_row 1; have h2 := hcs_row 2
    dsimp [normSq3, dot3] at h0 h1 h2
    linarith [h0, h1, h2, show Jω 0 * Jω 0 = Jω 0 ^ 2 by ring,
      show Jω 1 * Jω 1 = Jω 1 ^ 2 by ring, show Jω 2 * Jω 2 = Jω 2 ^ 2 by ring]
  have hdot : dot3 Jω ω ^ 2 ≤ normSq3 Jω * normSq3 ω := by
    dsimp [normSq3, dot3]
    have h01 := sq_nonneg (Jω 0 * ω 1 - Jω 1 * ω 0)
    have h02 := sq_nonneg (Jω 0 * ω 2 - Jω 2 * ω 0)
    have h12 := sq_nonneg (Jω 1 * ω 2 - Jω 2 * ω 1)
    nlinarith
  have hnn : 0 ≤ frobSq := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnw : 0 ≤ normSq3 ω :=
    add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hnw)
  rw [sq_abs, mul_pow, Real.sq_sqrt hnn]
  nlinarith [hdot, hJω_sq, hnw]

/-! ### Part 3: Beale–Kato–Majda Double-Exponential Bound & Prodi–Serrin Closure -/

/-- **Single-exponential Grönwall enstrophy bound**:
from `E'(s) ≤ C * M(s) * E(s)` on `[0, t]`, proves **`E t ≤ E 0 * exp(C * ∫₀ᵗ M)`**! -/
@[main_result, cite temam1997 "Chapter II (Grönwall enstrophy closure)"]
theorem bkm_single_exp_gronwall {E E' M : ℝ → ℝ} {C t : ℝ} (ht : 0 ≤ t)
    (hE : ∀ s ∈ Icc 0 t, HasDerivAt E (E' s) s)
    (hM_cont : ContinuousOn M (Icc 0 t))
    (hineq : ∀ s ∈ Icc 0 t, E' s ≤ C * M s * E s) :
    E t ≤ E 0 * Real.exp (C * ∫ s in (0 : ℝ)..t, M s) := by
  let A : ℝ → ℝ := fun s ↦ C * ∫ u in (0 : ℝ)..s, M u
  have hA_d : ∀ s ∈ Ioo 0 t, HasDerivAt A (C * M s) s := fun s hs ↦ by
    have hsm : StronglyMeasurableAtFilter M (𝓝 s) volume :=
      ⟨Ioo 0 t, Ioo_mem_nhds hs.1 hs.2,
        (hM_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
    have h1 := intervalIntegral.integral_hasDerivAt_right
      ((hM_cont.mono (Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc
        (μ := volume) hs.1.le)
      hsm
      (hM_cont.continuousAt (Icc_mem_nhds hs.1 hs.2))
    exact h1.const_mul C
  let ψ : ℝ → ℝ := fun s ↦ E s * Real.exp (-A s)
  have hψ_cont : ContinuousOn ψ (Icc 0 t) := by
    have hE_c : ContinuousOn E (Icc 0 t) := fun s hs ↦ (hE s hs).continuousAt.continuousWithinAt
    have hM_int : IntegrableOn M (uIcc 0 t) volume := by
      rw [uIcc_of_le ht]; exact hM_cont.integrableOn_Icc
    have hprim : ContinuousOn (fun s ↦ ∫ u in (0 : ℝ)..s, M u) (Icc 0 t) := by
      have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) hM_int
      rwa [uIcc_of_le ht] at h
    exact hE_c.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hprim).neg)
  have hψ_anti : AntitoneOn ψ (Icc 0 t) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hψ_cont
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        have hEA : HasDerivAt ψ (Real.exp (-A s) * (E' s - C * M s * E s)) s :=
          ((hE s (Ioo_subset_Icc_self hs)).mul ((hA_d s hs).neg.exp)).congr_deriv
            (by simp only [Pi.neg_apply]; ring)
        exact hEA.differentiableAt.differentiableWithinAt)
      fun s hs ↦ by
        rw [interior_Icc] at hs
        have hEA : HasDerivAt ψ (Real.exp (-A s) * (E' s - C * M s * E s)) s :=
          ((hE s (Ioo_subset_Icc_self hs)).mul ((hA_d s hs).neg.exp)).congr_deriv
            (by simp only [Pi.neg_apply]; ring)
        rw [hEA.deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
          (sub_nonpos.mpr (hineq s (Ioo_subset_Icc_self hs)))
  have hle := hψ_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  dsimp [ψ, A] at hle
  rw [intervalIntegral.integral_same, mul_zero, neg_zero, Real.exp_zero, mul_one] at hle
  have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (C * ∫ s in (0 : ℝ)..t, M s)).le
  rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul

/-- **Exact Beale–Kato–Majda (1984) double-exponential enstrophy bound**:
from `E'(s) ≤ C * W(s) * (e + E s) * log(e + E s)` (`E s ≥ 0`), proves unconditionally:
**`e + E t ≤ (e + E 0) ^ exp(C * ∫₀ᵗ W(s) ds)`**! -/
@[main_result, cite temam1997 "Chapter II (Beale–Kato–Majda double-exponential bound)"]
theorem bkm_double_exp_bound {E E' W : ℝ → ℝ} {C t : ℝ} (ht : 0 ≤ t)
    (hE_nn : ∀ s ∈ Icc 0 t, 0 ≤ E s)
    (hE : ∀ s ∈ Icc 0 t, HasDerivAt E (E' s) s)
    (hW_cont : ContinuousOn W (Icc 0 t))
    (hineq : ∀ s ∈ Icc 0 t,
      E' s ≤ C * W s * (Real.exp 1 + E s) * Real.log (Real.exp 1 + E s)) :
    Real.exp 1 + E t ≤
      (Real.exp 1 + E 0) ^ Real.exp (C * ∫ s in (0 : ℝ)..t, W s) := by
  let L : ℝ → ℝ := fun s ↦ Real.log (Real.exp 1 + E s)
  let L' : ℝ → ℝ := fun s ↦ E' s / (Real.exp 1 + E s)
  have hpos : ∀ s ∈ Icc 0 t, 0 < Real.exp 1 + E s := fun s hs ↦
    add_pos_of_pos_of_nonneg (Real.exp_pos 1) (hE_nn s hs)
  have hL_d : ∀ s ∈ Icc 0 t, HasDerivAt L (L' s) s := fun s hs ↦ by
    have hadd : HasDerivAt (fun r ↦ Real.exp 1 + E r) (E' s) s :=
      (hE s hs).const_add (Real.exp 1)
    exact ((Real.hasDerivAt_log (hpos s hs).ne').comp s hadd).congr_deriv (by rw [inv_mul_eq_div])
  have hL_ineq : ∀ s ∈ Icc 0 t, L' s ≤ C * W s * L s := fun s hs ↦ by
    dsimp [L', L]
    rw [div_le_iff₀ (hpos s hs)]
    linarith [hineq s hs]
  have hgron := bkm_single_exp_gronwall ht hL_d hW_cont hL_ineq
  have hexp := Real.exp_le_exp.mpr hgron
  have hL0 : Real.exp (L 0 * Real.exp (C * ∫ s in (0 : ℝ)..t, W s)) =
      (Real.exp 1 + E 0) ^ Real.exp (C * ∫ s in (0 : ℝ)..t, W s) := by
    rw [Real.rpow_def_of_pos (hpos 0 ⟨le_rfl, ht⟩)]
  rwa [show Real.exp (L t) = Real.exp 1 + E t from Real.exp_log (hpos t ⟨ht, le_rfl⟩), hL0] at hexp

/-- **Prodi–Serrin (`2 / p + 3 / q = 1, q > 3`) exact exponent identities**. -/
@[main_result, cite temam1997 "Chapter III (Prodi–Serrin scaling exponents)"]
theorem prodi_serrin_exponent_identities {q : ℝ} (hq : 3 < q) :
    let p := 2 * q / (q - 3)
    2 < p ∧ 2 / p + 3 / q = 1 ∧
    1 / (2 * q / 3) + 1 / (2 * q / (2 * q - 3)) = 1 ∧
    (1 - 3 / (2 * q)) * (2 * q / (2 * q - 3)) = 1 := by
  intro p
  have h1 : q - 3 ≠ 0 := by linarith
  have h2 : q ≠ 0 := by linarith
  have h3 : 2 * q - 3 ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [p]; rw [lt_div_iff₀ (by linarith)]; linarith
  · dsimp [p]; field_simp [h1, h2]; ring
  · field_simp [h2, h3]; ring
  · field_simp [h2, h3]

/-- **Prodi–Serrin weighted Young absorption** (closes enstrophy into `(ν / 2) D + C U_q^p E`):
for ANY `ν > 0, q > 3, C₀ ≥ 0, U ≥ 0, E ≥ 0, D ≥ 0`, `θ = (q + 3) / (2 q)`, and `p = 2 q / (q - 3)`:
**`C₀ * U * E^{(q - 3)/(2 q)} * D^{(q + 3)/(2 q)} ≤ (ν / 2) * D + C_{ν,q} * U^p * E`**! -/
@[main_result, cite temam1997 "Chapter III (Prodi–Serrin Young absorption)"]
theorem prodi_serrin_young_absorb {ν q C₀ U E D : ℝ}
    (hν : 0 < ν) (hq : 3 < q) (hC₀ : 0 ≤ C₀) (hU : 0 ≤ U) (hE : 0 ≤ E) (hD : 0 ≤ D) :
    let θ := (q + 3) / (2 * q)
    let p := 2 * q / (q - 3)
    let Cq := (1 - θ) * (C₀ * (θ / (ν / 2)) ^ θ) ^ p
    C₀ * U * E ^ (1 - θ) * D ^ θ ≤ (ν / 2) * D + Cq * U ^ p * E := by
  intro θ p Cq
  have hθ0 : 0 < θ := by dsimp [θ]; positivity
  have h1θ_eq : 1 - θ = (q - 3) / (2 * q) := by
    have hq0 : q ≠ 0 := by linarith
    dsimp [θ]; field_simp [hq0]; ring
  have h1θ : 0 < 1 - θ := by rw [h1θ_eq]; exact div_pos (by linarith) (by linarith)
  have hp_inv : (1 - θ) * p = 1 := by
    rw [h1θ_eq]; dsimp [p]
    have h1 : q - 3 ≠ 0 := by linarith
    have h2 : q ≠ 0 := by linarith
    field_simp [h1, h2]
  have hp_eq : 1 / (1 - θ) = p := by
    rw [div_eq_iff h1θ.ne']; linarith [hp_inv]
  set k : ℝ := (ν / 2) / θ
  have hk_pos : 0 < k := div_pos (half_pos hν) hθ0
  set a : ℝ := k * D
  set b : ℝ := (C₀ * (θ / (ν / 2)) ^ θ) ^ p * U ^ p * E
  have ha : 0 ≤ a := mul_nonneg hk_pos.le hD
  have hcoef_nn : 0 ≤ C₀ * (θ / (ν / 2)) ^ θ :=
    mul_nonneg hC₀ (Real.rpow_nonneg (div_pos hθ0 (half_pos hν)).le _)
  have hb : 0 ≤ b :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hcoef_nn _) (Real.rpow_nonneg hU _)) hE
  have hy := Real.geom_mean_le_arith_mean2_weighted hθ0.le h1θ.le ha hb (by ring)
  have ha_pow : a ^ θ = k ^ θ * D ^ θ := Real.mul_rpow hk_pos.le hD
  have hb_pow : b ^ (1 - θ) = (C₀ * (θ / (ν / 2)) ^ θ) * U * E ^ (1 - θ) := by
    dsimp [b]
    rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hcoef_nn _) (Real.rpow_nonneg hU _)) hE,
        Real.mul_rpow (Real.rpow_nonneg hcoef_nn _) (Real.rpow_nonneg hU _),
        ← Real.rpow_mul hcoef_nn, ← Real.rpow_mul hU,
        show p * (1 - θ) = 1 by linarith [hp_inv],
        Real.rpow_one, Real.rpow_one]
  have hk_cancel : k ^ θ * (θ / (ν / 2)) ^ θ = 1 := by
    rw [← Real.mul_rpow hk_pos.le (div_pos hθ0 (half_pos hν)).le]
    have : k * (θ / (ν / 2)) = 1 := by
      dsimp [k]; field_simp [hθ0.ne', (half_pos hν).ne']
    rw [this, Real.one_rpow]
  have hLHS : a ^ θ * b ^ (1 - θ) = C₀ * U * E ^ (1 - θ) * D ^ θ := by
    rw [ha_pow, hb_pow]
    calc k ^ θ * D ^ θ * (C₀ * (θ / (ν / 2)) ^ θ * U * E ^ (1 - θ))
        = (k ^ θ * (θ / (ν / 2)) ^ θ) * (C₀ * U * E ^ (1 - θ) * D ^ θ) := by ring
      _ = C₀ * U * E ^ (1 - θ) * D ^ θ := by rw [hk_cancel, one_mul]
  have hRHS : θ * a + (1 - θ) * b = (ν / 2) * D + Cq * U ^ p * E := by
    dsimp [a, b, k, Cq]
    have : θ * ((ν / 2) / θ * D) = (ν / 2) * D := by field_simp [hθ0.ne']
    rw [this]; ring
  rw [hLHS, hRHS] at hy
  exact hy

/-! ### Part 4: 3D Periodic Integration by Parts & Energy/Enstrophy Identities on `𝕋³` -/

/-- Three-dimensional product coordinates used for Fubini/FTC on the periodic cube `[0, L]³`. -/
abbrev Tri3 := ℝ × ℝ × ℝ

/-- Equivalence map from `ℝ × ℝ × ℝ` to `Vec3 = Fin 3 → ℝ`. -/
def toVec3 (p : Tri3) : Vec3 := ![p.1, p.2.1, p.2.2]

/-- Closed 3D periodic cube `[0, L]³` in `ℝ × ℝ × ℝ`. -/
def torusBox (L : ℝ) : Set Tri3 := Icc 0 L ×ˢ (Icc 0 L ×ˢ Icc 0 L)

/-- Product Lebesgue measure on `(0, L]³`. -/
noncomputable def torusMeas (L : ℝ) : Measure Tri3 :=
  (volume.restrict (Ioc 0 L)).prod
    ((volume.restrict (Ioc 0 L)).prod (volume.restrict (Ioc 0 L)))

instance instIsFiniteMeasure_torusMeas (L : ℝ) : IsFiniteMeasure (torusMeas L) := by
  unfold torusMeas
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) L)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  infer_instance

/-- Integral over the 3D periodic cube `𝕋³ = [0, L]³`. -/
noncomputable def torusIntegral3 (L : ℝ) (f : Vec3 → ℝ) : ℝ :=
  ∫ p : Tri3, f (toVec3 p) ∂torusMeas L

/-- Periodic `L^p` norm `(∫_{[0, L]³} |f(x)|^p dx)^{1/p}`. -/
noncomputable def torusLpNorm (L p : ℝ) (f : Vec3 → ℝ) : ℝ :=
  (torusIntegral3 L (fun x ↦ |f x| ^ p)) ^ (1 / p)

/-- Squared Frobenius norm `|∇u(x)|² = ∑_{k,i} (∂_i u_k(x))²`. -/
noncomputable def gradNormSq3 (u : Vec3 → Vec3) (x : Vec3) : ℝ :=
  ∑ k : Fin 3, ∑ i : Fin 3, partial3 i (fun y ↦ u y k) x ^ 2

/-- Componentwise 3D vector Laplacian `Δu(x) = (∂₀² + ∂₁² + ∂₂²) u(x)`. -/
noncomputable def laplacian3 (u : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  fun k ↦
    partial3 0 (partial3 0 (fun y ↦ u y k)) x +
    partial3 1 (partial3 1 (fun y ↦ u y k)) x +
    partial3 2 (partial3 2 (fun y ↦ u y k)) x

/-- Kinetic energy `½ ∫_{𝕋³} ‖u(x)‖² dx`. -/
noncomputable def kineticEnergy3 (L : ℝ) (u : Vec3 → Vec3) : ℝ :=
  (1 / 2 : ℝ) * torusIntegral3 L (fun x ↦ normSq3 (u x))

/-- Viscous dissipation functional `∫_{𝕋³} |∇u(x)|² dx`. -/
noncomputable def dissipation3 (L : ℝ) (u : Vec3 → Vec3) : ℝ :=
  torusIntegral3 L (gradNormSq3 u)

/-- Enstrophy `½ ∫_{𝕋³} ‖∇ × u(x)‖² dx`. -/
noncomputable def enstrophy3 (L : ℝ) (u : Vec3 → Vec3) : ℝ :=
  (1 / 2 : ℝ) * torusIntegral3 L (fun x ↦ normSq3 (curl3 u x))

/-- Higher dissipation functional `∫_{𝕋³} |∇(∇ × u)(x)|² dx`. -/
noncomputable def higherDissipation3 (L : ℝ) (u : Vec3 → Vec3) : ℝ :=
  torusIntegral3 L (gradNormSq3 (curl3 u))

/-- Boundary periodicity of a scalar function on `[0, L]³`. -/
def IsPeriodic3 (L : ℝ) (f : Vec3 → ℝ) : Prop :=
  ∀ x : Vec3, ∀ i : Fin 3, f (Function.update x i L) = f (Function.update x i 0)

/-- Boundary periodicity of a vector field on `[0, L]³`. -/
def IsPeriodicVec3 (L : ℝ) (u : Vec3 → Vec3) : Prop :=
  ∀ k : Fin 3, IsPeriodic3 L (fun x ↦ u x k)

lemma continuous_toVec3 : Continuous toVec3 := by
  refine continuous_pi fun i ↦ ?_
  fin_cases i
  · exact continuous_fst
  · exact continuous_fst.comp continuous_snd
  · exact continuous_snd.comp continuous_snd

lemma isCompact_torusBox (L : ℝ) : IsCompact (torusBox L) :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

lemma torusMeas_eq_restrict (L : ℝ) :
    torusMeas L = volume.restrict (Ioc 0 L ×ˢ (Ioc 0 L ×ˢ Ioc 0 L)) := by
  unfold torusMeas
  rw [Measure.prod_restrict, Measure.prod_restrict]
  rfl

lemma ae_mem_torusBox (L : ℝ) : ∀ᵐ p : Tri3 ∂torusMeas L, p ∈ torusBox L := by
  rw [torusMeas_eq_restrict]
  have hm : MeasurableSet (Ioc (0 : ℝ) L ×ˢ (Ioc (0 : ℝ) L ×ˢ Ioc (0 : ℝ) L)) :=
    measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc)
  filter_upwards [ae_restrict_mem hm] with p hp
  exact ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2.1, Ioc_subset_Icc_self hp.2.2⟩

lemma integrable_torusMeas_of_continuousOn {L : ℝ} {f : Vec3 → ℝ}
    (hf : ContinuousOn (fun p ↦ f (toVec3 p)) (torusBox L)) :
    Integrable (fun p ↦ f (toVec3 p)) (torusMeas L) := by
  rw [torusMeas_eq_restrict]
  have hi : IntegrableOn (fun p ↦ f (toVec3 p)) (torusBox L) volume :=
    hf.integrableOn_compact (isCompact_torusBox L)
  exact hi.mono_set (Set.prod_mono Ioc_subset_Icc_self
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))

lemma memLp_torusMeas_of_continuousOn {L p : ℝ} {f : Vec3 → ℝ}
    (hf : ContinuousOn (fun q ↦ f (toVec3 q)) (torusBox L)) :
    MemLp (fun q ↦ f (toVec3 q)) (ENNReal.ofReal p) (torusMeas L) := by
  obtain ⟨C, hC⟩ := (isCompact_torusBox L).exists_bound_of_continuousOn hf
  refine MemLp.of_bound (integrable_torusMeas_of_continuousOn hf).aestronglyMeasurable C ?_
  filter_upwards [ae_mem_torusBox L] with q hq
  exact hC q hq

lemma torusIntegral3_add {L : ℝ} {f g : Vec3 → ℝ}
    (hf : ContinuousOn (fun p ↦ f (toVec3 p)) (torusBox L))
    (hg : ContinuousOn (fun p ↦ g (toVec3 p)) (torusBox L)) :
    torusIntegral3 L (fun x ↦ f x + g x) = torusIntegral3 L f + torusIntegral3 L g :=
  integral_add (integrable_torusMeas_of_continuousOn hf) (integrable_torusMeas_of_continuousOn hg)

lemma torusIntegral3_sub {L : ℝ} {f g : Vec3 → ℝ}
    (hf : ContinuousOn (fun p ↦ f (toVec3 p)) (torusBox L))
    (hg : ContinuousOn (fun p ↦ g (toVec3 p)) (torusBox L)) :
    torusIntegral3 L (fun x ↦ f x - g x) = torusIntegral3 L f - torusIntegral3 L g :=
  integral_sub (integrable_torusMeas_of_continuousOn hf) (integrable_torusMeas_of_continuousOn hg)

lemma torusIntegral3_const_mul {L c : ℝ} {f : Vec3 → ℝ} :
    torusIntegral3 L (fun x ↦ c * f x) = c * torusIntegral3 L f :=
  integral_const_mul c _

lemma torusIntegral3_neg {L : ℝ} {f : Vec3 → ℝ} :
    torusIntegral3 L (fun x ↦ -f x) = -torusIntegral3 L f :=
  integral_neg _

lemma torusIntegral3_nonneg {L : ℝ} {f : Vec3 → ℝ}
    (hf : ∀ p ∈ torusBox L, 0 ≤ f (toVec3 p)) :
    0 ≤ torusIntegral3 L f := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [ae_mem_torusBox L] with p hp
  exact hf p hp

lemma torusIntegral3_mono {L : ℝ} {f g : Vec3 → ℝ}
    (hf : ContinuousOn (fun p ↦ f (toVec3 p)) (torusBox L))
    (hg : ContinuousOn (fun p ↦ g (toVec3 p)) (torusBox L))
    (hle : ∀ p ∈ torusBox L, f (toVec3 p) ≤ g (toVec3 p)) :
    torusIntegral3 L f ≤ torusIntegral3 L g := by
  refine integral_mono_ae (integrable_torusMeas_of_continuousOn hf)
    (integrable_torusMeas_of_continuousOn hg) ?_
  filter_upwards [ae_mem_torusBox L] with p hp
  exact hle p hp

lemma torusIntegral3_const {L c : ℝ} (hL : 0 ≤ L) :
    torusIntegral3 L (fun _ ↦ c) = L ^ 3 * c := by
  unfold torusIntegral3
  rw [integral_const, smul_eq_mul]
  congr 1
  rw [torusMeas_eq_restrict, Measure.real, Measure.restrict_apply_univ,
    Measure.volume_eq_prod, Measure.volume_eq_prod,
    Measure.prod_prod, Measure.prod_prod,
    Real.volume_Ioc]
  rw [sub_zero, ← ENNReal.ofReal_mul hL, ← ENNReal.ofReal_mul hL,
    ENNReal.toReal_ofReal (by positivity)]
  ring

lemma normSq3_nonneg (a : Vec3) : 0 ≤ normSq3 a :=
  add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)

lemma dot3_comm (a b : Vec3) : dot3 a b = dot3 b a := by unfold dot3; ring

lemma dot3_sq_le_normSq3 (a b : Vec3) : dot3 a b ^ 2 ≤ normSq3 a * normSq3 b := by
  dsimp [dot3, normSq3]
  have h01 := sq_nonneg (a 0 * b 1 - a 1 * b 0)
  have h02 := sq_nonneg (a 0 * b 2 - a 2 * b 0)
  have h12 := sq_nonneg (a 1 * b 2 - a 2 * b 1)
  nlinarith

lemma abs_dot3_le_sqrt_mul_sqrt (a b : Vec3) :
    |dot3 a b| ≤ Real.sqrt (normSq3 a) * Real.sqrt (normSq3 b) := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [sq_abs, mul_pow, Real.sq_sqrt (normSq3_nonneg a), Real.sq_sqrt (normSq3_nonneg b)]
  exact dot3_sq_le_normSq3 a b

lemma partial3_mul_eq {i : Fin 3} {f g : Vec3 → ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partial3 i (fun y ↦ f y * g y) x = f x * partial3 i g x + g x * partial3 i f x := by
  unfold partial3
  have hm := hf.hasFDerivAt.mul hg.hasFDerivAt
  change (fderiv ℝ (f * g) x) (Pi.single i 1) = _
  rw [hm.fderiv, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]

lemma partial3_add_eq {i : Fin 3} {f g : Vec3 → ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partial3 i (fun y ↦ f y + g y) x = partial3 i f x + partial3 i g x := by
  unfold partial3
  have hm := hf.hasFDerivAt.add hg.hasFDerivAt
  change (fderiv ℝ (f + g) x) (Pi.single i 1) = _
  rw [hm.fderiv, add_apply]

lemma hasDerivAt_update_partial3 {i : Fin 3} {f : Vec3 → ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun s : ℝ ↦ f (Function.update x i s)) (partial3 i f x) (x i) := by
  have hline : HasDerivAt (fun s : ℝ ↦ Function.update x i s) (Pi.single i (1 : ℝ)) (x i) := by
    have heq : (fun s : ℝ ↦ Function.update x i s) =
        fun s ↦ x + (s - x i) • Pi.single i (1 : ℝ) := by
      funext s; ext j
      by_cases h : j = i
      · subst h; simp
      · simp [h]
    rw [heq]
    have h1 := ((hasDerivAt_id (x i)).sub_const (x i)).smul_const (Pi.single i (1 : ℝ) : Vec3)
    simpa using h1.const_add x
  have hx : Function.update x i (x i) = x := Function.update_eq_self i x
  have hc := (hx.symm ▸ hf.hasFDerivAt).comp_hasDerivAt (x i) hline
  simpa [partial3, hx, Function.comp_def] using hc

lemma intervalIntegral_partial3_eq_sub {L : ℝ} (hL : 0 ≤ L) {i : Fin 3} {f : Vec3 → ℝ}
    {x : Vec3}
    (hd : ∀ s ∈ Icc 0 L, DifferentiableAt ℝ f (Function.update x i s))
    (hc : ContinuousOn (fun s ↦ partial3 i f (Function.update x i s)) (Icc 0 L)) :
    ∫ s in (0 : ℝ)..L, partial3 i f (Function.update x i s) =
      f (Function.update x i L) - f (Function.update x i 0) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s ↦ f (Function.update x i s)) (fun s hs ↦ ?_)
    (hc.intervalIntegrable_of_Icc hL)
  rw [uIcc_of_le hL] at hs
  have h := hasDerivAt_update_partial3 (i := i) (f := f) (x := Function.update x i s) (hd s hs)
  simpa [Function.update_idem, Function.update_self] using h

/-- **3D Periodic Fundamental Theorem of Calculus**:
if `f : Vec3 → ℝ` is `C¹` on `[0, L]³` and `L`-periodic in coordinate `i`, then
`∫_{[0, L]³} ∂_i f(x) dx = 0`. -/
theorem torusIntegral3_partial3_eq_zero {L : ℝ} (hL : 0 ≤ L) {i : Fin 3} {f : Vec3 → ℝ}
    (hd : ∀ p ∈ torusBox L, DifferentiableAt ℝ f (toVec3 p))
    (hc : ContinuousOn (fun p ↦ partial3 i f (toVec3 p)) (torusBox L))
    (hper : IsPeriodic3 L f) :
    torusIntegral3 L (partial3 i f) = 0 := by
  set μ : Measure ℝ := volume.restrict (Ioc 0 L)
  have hint : Integrable (fun p : Tri3 ↦ partial3 i f (toVec3 p)) (torusMeas L) :=
    integrable_torusMeas_of_continuousOn hc
  fin_cases i
  · -- i = 0
    have hswap : ∫ p : Tri3, partial3 0 f (toVec3 p) ∂μ.prod (μ.prod μ) =
        ∫ q : ℝ × ℝ, ∫ a : ℝ, partial3 0 f (toVec3 (a, q)) ∂μ ∂μ.prod μ :=
      integral_prod_symm (fun p : Tri3 ↦ partial3 0 f (toVec3 p)) hint
    change ∫ p : Tri3, partial3 0 f (toVec3 p) ∂μ.prod (μ.prod μ) = 0
    rw [hswap]
    refine integral_eq_zero_of_ae ?_
    have hm : MeasurableSet (Ioc (0 : ℝ) L ×ˢ Ioc (0 : ℝ) L) :=
      measurableSet_Ioc.prod measurableSet_Ioc
    have hae : ∀ᵐ q : ℝ × ℝ ∂μ.prod μ, q ∈ Ioc 0 L ×ˢ Ioc 0 L := by
      rw [Measure.prod_restrict]; exact ae_restrict_mem hm
    filter_upwards [hae] with q hq
    rw [show ∫ a : ℝ, partial3 0 f (toVec3 (a, q)) ∂μ =
        ∫ a in (0 : ℝ)..L, partial3 0 f (Function.update ![0, q.1, q.2] 0 a) by
      rw [intervalIntegral.integral_of_le hL]
      refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_)
      exact congrArg (partial3 0 f) (by ext j; fin_cases j <;> simp [toVec3])]
    rw [intervalIntegral_partial3_eq_sub hL
      (fun s hs ↦ by
        have h := hd (s, q.1, q.2) ⟨hs, Ioc_subset_Icc_self hq.1, Ioc_subset_Icc_self hq.2⟩
        have heq : Function.update ![0, q.1, q.2] 0 s = toVec3 (s, q.1, q.2) := by
          ext j; fin_cases j <;> simp [toVec3]
        rwa [heq])
      (by
        have hmap : ContinuousOn (fun s : ℝ ↦ (s, q.1, q.2)) (Icc 0 L) :=
          (continuous_id.prodMk continuous_const).continuousOn
        have hcomp := hc.comp hmap fun s hs ↦
          ⟨hs, Ioc_subset_Icc_self hq.1, Ioc_subset_Icc_self hq.2⟩
        refine hcomp.congr fun s _ ↦ ?_
        congr 1; ext j; fin_cases j <;> simp [toVec3])]
    exact sub_eq_zero.mpr (hper ![0, q.1, q.2] 0)
  · -- i = 1
    change ∫ p : Tri3, partial3 1 f (toVec3 p) ∂μ.prod (μ.prod μ) = 0
    rw [integral_prod (fun p : Tri3 ↦ partial3 1 f (toVec3 p)) hint]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    have hint_bc : Integrable (fun q : ℝ × ℝ ↦ partial3 1 f (toVec3 (a, q))) (μ.prod μ) := by
      have hcont_bc : ContinuousOn (fun q : ℝ × ℝ ↦ partial3 1 f (toVec3 (a, q)))
          (Icc 0 L ×ˢ Icc 0 L) :=
        hc.comp (continuous_const.prodMk continuous_id).continuousOn
          fun q hq ↦ ⟨Ioc_subset_Icc_self ha, hq⟩
      rw [Measure.prod_restrict]
      exact (hcont_bc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    rw [integral_prod_symm (fun q : ℝ × ℝ ↦ partial3 1 f (toVec3 (a, q))) hint_bc]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with c hc_mem
    rw [show ∫ b : ℝ, partial3 1 f (toVec3 (a, b, c)) ∂μ =
        ∫ b in (0 : ℝ)..L, partial3 1 f (Function.update ![a, 0, c] 1 b) by
      rw [intervalIntegral.integral_of_le hL]
      refine integral_congr_ae (Eventually.of_forall fun b ↦ ?_)
      exact congrArg (partial3 1 f) (by ext j; fin_cases j <;> simp [toVec3])]
    rw [intervalIntegral_partial3_eq_sub hL
      (fun s hs ↦ by
        have h := hd (a, s, c) ⟨Ioc_subset_Icc_self ha, hs, Ioc_subset_Icc_self hc_mem⟩
        have heq : Function.update ![a, 0, c] 1 s = toVec3 (a, s, c) := by
          ext j; fin_cases j <;> simp [toVec3]
        rwa [heq])
      (by
        have hmap : ContinuousOn (fun s : ℝ ↦ (a, s, c)) (Icc 0 L) :=
          (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
        have hcomp := hc.comp hmap fun s hs ↦
          ⟨Ioc_subset_Icc_self ha, hs, Ioc_subset_Icc_self hc_mem⟩
        refine hcomp.congr fun s _ ↦ ?_
        congr 1; ext j; fin_cases j <;> simp [toVec3])]
    exact sub_eq_zero.mpr (hper ![a, 0, c] 1)
  · -- i = 2
    change ∫ p : Tri3, partial3 2 f (toVec3 p) ∂μ.prod (μ.prod μ) = 0
    rw [integral_prod (fun p : Tri3 ↦ partial3 2 f (toVec3 p)) hint]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
    have hint_bc : Integrable (fun q : ℝ × ℝ ↦ partial3 2 f (toVec3 (a, q))) (μ.prod μ) := by
      have hcont_bc : ContinuousOn (fun q : ℝ × ℝ ↦ partial3 2 f (toVec3 (a, q)))
          (Icc 0 L ×ˢ Icc 0 L) :=
        hc.comp (continuous_const.prodMk continuous_id).continuousOn
          fun q hq ↦ ⟨Ioc_subset_Icc_self ha, hq⟩
      rw [Measure.prod_restrict]
      exact (hcont_bc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    rw [integral_prod _ hint_bc]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with b hb
    rw [show ∫ c : ℝ, partial3 2 f (toVec3 (a, b, c)) ∂μ =
        ∫ c in (0 : ℝ)..L, partial3 2 f (Function.update ![a, b, 0] 2 c) by
      rw [intervalIntegral.integral_of_le hL]
      refine integral_congr_ae (Eventually.of_forall fun c ↦ ?_)
      exact congrArg (partial3 2 f) (by ext j; fin_cases j <;> simp [toVec3])]
    rw [intervalIntegral_partial3_eq_sub hL
      (fun s hs ↦ by
        have h := hd (a, b, s) ⟨Ioc_subset_Icc_self ha, Ioc_subset_Icc_self hb, hs⟩
        have heq : Function.update ![a, b, 0] 2 s = toVec3 (a, b, s) := by
          ext j; fin_cases j <;> simp [toVec3]
        rwa [heq])
      (by
        have hmap : ContinuousOn (fun s : ℝ ↦ (a, b, s)) (Icc 0 L) :=
          (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
        have hcomp := hc.comp hmap fun s hs ↦
          ⟨Ioc_subset_Icc_self ha, Ioc_subset_Icc_self hb, hs⟩
        refine hcomp.congr fun s _ ↦ ?_
        congr 1; ext j; fin_cases j <;> simp [toVec3])]
    exact sub_eq_zero.mpr (hper ![a, b, 0] 2)

/-- **3D Periodic Divergence Theorem**: `∫_{𝕋³} div(F) dx = 0` for any `C¹`, `L`-periodic
vector field `F : Vec3 → Vec3` (see [temam1997], Chapter I). -/
@[main_result, cite temam1997 "Chapter I (3D periodic divergence theorem)"]
theorem torusIntegral3_div3_eq_zero {L : ℝ} (hL : 0 ≤ L) {F : Vec3 → Vec3}
    (hd : ∀ p ∈ torusBox L, ∀ k : Fin 3, DifferentiableAt ℝ (fun y ↦ F y k) (toVec3 p))
    (hc : ∀ k : Fin 3, ContinuousOn (fun p ↦ partial3 k (fun y ↦ F y k) (toVec3 p)) (torusBox L))
    (hper : IsPeriodicVec3 L F) :
    torusIntegral3 L (div3 F) = 0 := by
  unfold div3
  rw [torusIntegral3_add ((hc 0).add (hc 1)) (hc 2), torusIntegral3_add (hc 0) (hc 1)]
  rw [torusIntegral3_partial3_eq_zero hL (f := fun y ↦ F y 0)
        (fun p hp ↦ hd p hp 0) (hc 0) (hper 0),
      torusIntegral3_partial3_eq_zero hL (f := fun y ↦ F y 1)
        (fun p hp ↦ hd p hp 1) (hc 1) (hper 1),
      torusIntegral3_partial3_eq_zero hL (f := fun y ↦ F y 2)
        (fun p hp ↦ hd p hp 2) (hc 2) (hper 2)]
  ring

/-- **3D Periodic Integration by Parts**: `∫_{𝕋³} f ∂_i g = -∫_{𝕋³} (∂_i f) g`. -/
theorem torusIntegral3_ibp {L : ℝ} (hL : 0 ≤ L) {i : Fin 3} {f g : Vec3 → ℝ}
    (hdf : ∀ p ∈ torusBox L, DifferentiableAt ℝ f (toVec3 p))
    (hdg : ∀ p ∈ torusBox L, DifferentiableAt ℝ g (toVec3 p))
    (hcf : ContinuousOn (fun p ↦ f (toVec3 p)) (torusBox L))
    (hcg : ContinuousOn (fun p ↦ g (toVec3 p)) (torusBox L))
    (hcpf : ContinuousOn (fun p ↦ partial3 i f (toVec3 p)) (torusBox L))
    (hcpg : ContinuousOn (fun p ↦ partial3 i g (toVec3 p)) (torusBox L))
    (hpf : IsPeriodic3 L f) (hpg : IsPeriodic3 L g) :
    torusIntegral3 L (fun x ↦ f x * partial3 i g x) =
      -torusIntegral3 L (fun x ↦ partial3 i f x * g x) := by
  have h0 : torusIntegral3 L (partial3 i (fun x ↦ f x * g x)) = 0 := by
    refine torusIntegral3_partial3_eq_zero hL
      (fun p hp ↦ (hdf p hp).mul (hdg p hp)) ?_ (fun x j ↦ by simp [hpf x j, hpg x j])
    refine ((hcf.mul hcpg).add (hcg.mul hcpf)).congr fun p hp ↦ ?_
    exact partial3_mul_eq (hdf p hp) (hdg p hp)
  have heq : torusIntegral3 L (partial3 i (fun x ↦ f x * g x)) =
      torusIntegral3 L (fun x ↦ f x * partial3 i g x) +
      torusIntegral3 L (fun x ↦ g x * partial3 i f x) := by
    rw [← torusIntegral3_add (hcf.mul hcpg) (hcg.mul hcpf)]
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_torusBox L] with p hp
    exact partial3_mul_eq (hdf p hp) (hdg p hp)
  have hcomm : torusIntegral3 L (fun x ↦ g x * partial3 i f x) =
      torusIntegral3 L (fun x ↦ partial3 i f x * g x) := by
    unfold torusIntegral3; congr 1; funext p; ring
  linarith

/-- **3D Periodic Green's Identity**: `∫_{𝕋³} (Δu) · v = -∫_{𝕋³} ∇u : ∇v`. -/
theorem torusIntegral3_lap3_dot_eq_neg_grad {L : ℝ} (hL : 0 ≤ L) {u v : Vec3 → Vec3}
    (hdu : ∀ p ∈ torusBox L, ∀ k i : Fin 3,
      DifferentiableAt ℝ (partial3 i (fun y ↦ u y k)) (toVec3 p))
    (hdv : ∀ p ∈ torusBox L, ∀ k : Fin 3, DifferentiableAt ℝ (fun y ↦ v y k) (toVec3 p))
    (hcv : ∀ k : Fin 3, ContinuousOn (fun p ↦ v (toVec3 p) k) (torusBox L))
    (hcpv : ∀ k i : Fin 3,
      ContinuousOn (fun p ↦ partial3 i (fun y ↦ v y k) (toVec3 p)) (torusBox L))
    (hcpu : ∀ k i : Fin 3,
      ContinuousOn (fun p ↦ partial3 i (fun y ↦ u y k) (toVec3 p)) (torusBox L))
    (hc2u : ∀ k i : Fin 3,
      ContinuousOn (fun p ↦ partial3 i (partial3 i (fun y ↦ u y k)) (toVec3 p)) (torusBox L))
    (hpv : IsPeriodicVec3 L v)
    (hpu : ∀ k i : Fin 3, IsPeriodic3 L (partial3 i (fun y ↦ u y k))) :
    torusIntegral3 L (fun x ↦ dot3 (laplacian3 u x) (v x)) =
      -torusIntegral3 L (fun x ↦
        ∑ k : Fin 3, ∑ i : Fin 3,
          partial3 i (fun y ↦ u y k) x * partial3 i (fun y ↦ v y k) x) := by
  have hterm : ∀ k i : Fin 3,
      torusIntegral3 L (fun x ↦ partial3 i (partial3 i (fun y ↦ u y k)) x * v x k) =
        -torusIntegral3 L (fun x ↦
          partial3 i (fun y ↦ u y k) x * partial3 i (fun y ↦ v y k) x) := fun k i ↦ by
    have h := torusIntegral3_ibp hL (i := i) (f := fun x ↦ v x k)
      (g := partial3 i (fun y ↦ u y k))
      (fun p hp ↦ hdv p hp k) (fun p hp ↦ hdu p hp k i)
      (hcv k) (hcpu k i) (hcpv k i) (hc2u k i) (hpv k) (hpu k i)
    have h1 : torusIntegral3 L (fun x ↦ partial3 i (partial3 i (fun y ↦ u y k)) x * v x k) =
        torusIntegral3 L (fun x ↦ v x k * partial3 i (partial3 i (fun y ↦ u y k)) x) := by
      unfold torusIntegral3; congr 1; funext p; ring
    have h2 : torusIntegral3 L (fun x ↦
          partial3 i (fun y ↦ v y k) x * partial3 i (fun y ↦ u y k) x) =
        torusIntegral3 L (fun x ↦
          partial3 i (fun y ↦ u y k) x * partial3 i (fun y ↦ v y k) x) := by
      unfold torusIntegral3; congr 1; funext p; ring
    rw [h1, h, h2]
  have hsplit_lhs : torusIntegral3 L (fun x ↦ dot3 (laplacian3 u x) (v x)) =
      ∑ k : Fin 3, ∑ i : Fin 3,
        torusIntegral3 L (fun x ↦ partial3 i (partial3 i (fun y ↦ u y k)) x * v x k) := by
    have heq : (fun x ↦ dot3 (laplacian3 u x) (v x)) =
        fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3,
          partial3 i (partial3 i (fun y ↦ u y k)) x * v x k := by
      funext x; simp [dot3, laplacian3, Fin.sum_univ_three]; ring
    rw [heq]; unfold torusIntegral3; dsimp only
    rw [integral_finsetSum _ fun k _ ↦
      integrable_finsetSum _ fun i _ ↦
        integrable_torusMeas_of_continuousOn (f := fun x ↦ partial3 i (partial3 i
          (fun y ↦ u y k)) x * v x k) ((hc2u k i).mul (hcv k))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact integral_finsetSum _ fun i _ ↦
      integrable_torusMeas_of_continuousOn (f := fun x ↦ partial3 i (partial3 i
        (fun y ↦ u y k)) x * v x k) ((hc2u k i).mul (hcv k))
  have hsplit_rhs : torusIntegral3 L (fun x ↦
        ∑ k : Fin 3, ∑ i : Fin 3,
          partial3 i (fun y ↦ u y k) x * partial3 i (fun y ↦ v y k) x) =
      ∑ k : Fin 3, ∑ i : Fin 3,
        torusIntegral3 L (fun x ↦
          partial3 i (fun y ↦ u y k) x * partial3 i (fun y ↦ v y k) x) := by
    unfold torusIntegral3; dsimp only
    rw [integral_finsetSum _ fun k _ ↦
      integrable_finsetSum _ fun i _ ↦
        integrable_torusMeas_of_continuousOn (f := fun x ↦ partial3 i (fun y ↦ u y k) x *
          partial3 i (fun y ↦ v y k) x) ((hcpu k i).mul (hcpv k i))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    exact integral_finsetSum _ fun i _ ↦
      integrable_torusMeas_of_continuousOn (f := fun x ↦ partial3 i (fun y ↦ u y k) x *
        partial3 i (fun y ↦ v y k) x) ((hcpu k i).mul (hcpv k i))
  rw [hsplit_lhs, hsplit_rhs]
  simp_rw [hterm, Finset.sum_neg_distrib]

/-- Differentiation under the 3D torus integral using compactness of
`[t₀ - δ, t₀ + δ] × [0, L]³`. -/
lemma hasDerivAt_torusIntegral3 {L t₀ δ : ℝ} (hδ : 0 < δ) {F F' : ℝ → Vec3 → ℝ}
    (hF_cont : ContinuousOn (fun q : ℝ × Tri3 ↦ F q.1 (toVec3 q.2))
      (Icc (t₀ - δ) (t₀ + δ) ×ˢ torusBox L))
    (hF'_cont : ContinuousOn (fun q : ℝ × Tri3 ↦ F' q.1 (toVec3 q.2))
      (Icc (t₀ - δ) (t₀ + δ) ×ˢ torusBox L))
    (hdiff : ∀ p ∈ torusBox L, ∀ s ∈ Icc (t₀ - δ) (t₀ + δ),
      HasDerivAt (fun r ↦ F r (toVec3 p)) (F' s (toVec3 p)) s) :
    HasDerivAt (fun s ↦ torusIntegral3 L (F s)) (torusIntegral3 L (F' t₀)) t₀ := by
  have hs_mem : Icc (t₀ - δ) (t₀ + δ) ∈ 𝓝 t₀ := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc.prod (isCompact_torusBox L)).exists_bound_of_continuousOn hF'_cont
  have hF_meas : ∀ᶠ s in 𝓝 t₀, AEStronglyMeasurable (fun p ↦ F s (toVec3 p)) (torusMeas L) := by
    filter_upwards [hs_mem] with s hs
    exact (integrable_torusMeas_of_continuousOn
      (hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun p hp ↦ ⟨hs, hp⟩)).aestronglyMeasurable
  have hF_int : Integrable (fun p ↦ F t₀ (toVec3 p)) (torusMeas L) :=
    integrable_torusMeas_of_continuousOn
      (hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun p hp ↦ ⟨⟨by linarith, by linarith⟩, hp⟩)
  have hF'_meas : AEStronglyMeasurable (fun p ↦ F' t₀ (toVec3 p)) (torusMeas L) :=
    (integrable_torusMeas_of_continuousOn
      (hF'_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun p hp ↦ ⟨⟨by linarith, by linarith⟩, hp⟩)).aestronglyMeasurable
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun s p ↦ F s (toVec3 p)) (F' := fun s p ↦ F' s (toVec3 p))
    (bound := fun _ ↦ C) hs_mem
    hF_meas hF_int hF'_meas ?_ (integrable_const C) ?_).2
  · filter_upwards [ae_mem_torusBox L] with p hp s hs
    exact hC (s, p) ⟨hs, hp⟩
  · filter_upwards [ae_mem_torusBox L] with p hp s hs
    exact hdiff p hp s hs

/-- **Exact 3D enstrophy–dissipation identity on `𝕋³`**:
for any `C²`, `L`-periodic divergence-free vector field `u`,
`∫_{𝕋³} ‖∇ × u‖² dx = ∫_{𝕋³} |∇u|² dx` (hence `enstrophy3 L u = ½ dissipation3 L u`;
see [temam1997], Chapter I). -/
@[main_result, cite temam1997 "Chapter I (Enstrophy equals half dissipation on T^3)"]
theorem ns3d_enstrophy_eq_half_dissipation_torus {L : ℝ} (hL : 0 ≤ L) {u : Vec3 → Vec3}
    (hcu : ∀ p ∈ torusBox L, ∀ k : Fin 3, ContDiffAt ℝ 2 (fun y ↦ u y k) (toVec3 p))
    (_hdiv : ∀ p ∈ torusBox L, div3 u (toVec3 p) = 0)
    (_hdiv_d : ∀ p ∈ torusBox L, DifferentiableAt ℝ (div3 u) (toVec3 p))
    (hdiv_p : ∀ p ∈ torusBox L, ∀ k : Fin 3, partial3 k (div3 u) (toVec3 p) = 0)
    (hc_grad : ∀ k i : Fin 3,
      ContinuousOn (fun p ↦ partial3 i (fun y ↦ u y k) (toVec3 p)) (torusBox L))
    (_hc_u : ∀ k : Fin 3, ContinuousOn (fun p ↦ u (toVec3 p) k) (torusBox L))
    (hc_conv_d : ∀ i : Fin 3,
      ContinuousOn (fun p ↦ partial3 i (fun y ↦ convect3 (u y) u y i) (toVec3 p)) (torusBox L))
    (hpu : IsPeriodicVec3 L u)
    (hpd : ∀ k i : Fin 3, IsPeriodic3 L (partial3 i (fun y ↦ u y k))) :
    torusIntegral3 L (fun x ↦ normSq3 (curl3 u x)) = dissipation3 L u := by
  let F : Vec3 → Vec3 := fun y ↦ convect3 (u y) u y
  have hF_diff : ∀ p ∈ torusBox L, ∀ i : Fin 3,
      DifferentiableAt ℝ (fun y ↦ F y i) (toVec3 p) := fun p hp i ↦ by
    have hdu : ∀ k : Fin 3, DifferentiableAt ℝ (fun y ↦ u y k) (toVec3 p) :=
      fun k ↦ (hcu p hp k).differentiableAt (by norm_num)
    have hdp : ∀ j : Fin 3, DifferentiableAt ℝ (partial3 j (fun y ↦ u y i)) (toVec3 p) :=
      fun j ↦ diffAt_partial3 (hcu p hp i)
    exact (((hdu 0).mul (hdp 0)).add ((hdu 1).mul (hdp 1))).add ((hdu 2).mul (hdp 2))
  have hF_per : IsPeriodicVec3 L F := fun i x j ↦ by
    dsimp [F, convect3]
    have hp0 := hpu 0 x j; have hp1 := hpu 1 x j; have hp2 := hpu 2 x j
    dsimp only at hp0 hp1 hp2
    rw [hp0, hp1, hp2, hpd i 0 x j, hpd i 1 x j, hpd i 2 x j]
  have hdiv_zero : torusIntegral3 L (div3 F) = 0 :=
    torusIntegral3_div3_eq_zero hL hF_diff hc_conv_d hF_per
  have hpt : ∀ p ∈ torusBox L,
      gradNormSq3 u (toVec3 p) - normSq3 (curl3 u (toVec3 p)) = div3 F (toVec3 p) := by
    intro p hp
    have hdu : ∀ k : Fin 3, DifferentiableAt ℝ (fun y ↦ u y k) (toVec3 p) :=
      fun k ↦ (hcu p hp k).differentiableAt (by norm_num)
    have hdp : ∀ k j : Fin 3, DifferentiableAt ℝ (partial3 j (fun y ↦ u y k)) (toVec3 p) :=
      fun k j ↦ diffAt_partial3 (hcu p hp k)
    have hdivF : div3 F (toVec3 p) =
        (∑ i : Fin 3, ∑ k : Fin 3,
          partial3 i (fun y ↦ u y k) (toVec3 p) * partial3 k (fun y ↦ u y i) (toVec3 p)) +
        dot3 (u (toVec3 p)) (grad3 (div3 u) (toVec3 p)) := by
      have hi : ∀ i : Fin 3,
          partial3 i (fun y ↦ F y i) (toVec3 p) =
            (partial3 i (fun y ↦ u y 0) (toVec3 p) * partial3 0 (fun y ↦ u y i) (toVec3 p) +
             partial3 i (fun y ↦ u y 1) (toVec3 p) * partial3 1 (fun y ↦ u y i) (toVec3 p) +
             partial3 i (fun y ↦ u y 2) (toVec3 p) * partial3 2 (fun y ↦ u y i) (toVec3 p)) +
            (u (toVec3 p) 0 * partial3 0 (partial3 i (fun y ↦ u y i)) (toVec3 p) +
             u (toVec3 p) 1 * partial3 1 (partial3 i (fun y ↦ u y i)) (toVec3 p) +
             u (toVec3 p) 2 * partial3 2 (partial3 i (fun y ↦ u y i)) (toVec3 p)) := fun i ↦ by
        dsimp [F, convect3]
        rw [partial3_add_eq (((hdu 0).fun_mul (hdp i 0)).fun_add ((hdu 1).fun_mul (hdp i 1)))
              ((hdu 2).fun_mul (hdp i 2)),
            partial3_add_eq ((hdu 0).fun_mul (hdp i 0)) ((hdu 1).fun_mul (hdp i 1)),
            partial3_mul_eq (hdu 0) (hdp i 0),
            partial3_mul_eq (hdu 1) (hdp i 1),
            partial3_mul_eq (hdu 2) (hdp i 2),
            partial3_comm (i := i) (j := 0) (hcu p hp i),
            partial3_comm (i := i) (j := 1) (hcu p hp i),
            partial3_comm (i := i) (j := 2) (hcu p hp i)]
        ring
      have hgk : ∀ k : Fin 3,
          partial3 k (div3 u) (toVec3 p) =
            partial3 k (partial3 0 (fun y ↦ u y 0)) (toVec3 p) +
            partial3 k (partial3 1 (fun y ↦ u y 1)) (toVec3 p) +
            partial3 k (partial3 2 (fun y ↦ u y 2)) (toVec3 p) := fun k ↦ by
        unfold div3
        rw [partial3_add_eq ((hdp 0 0).fun_add (hdp 1 1)) (hdp 2 2),
            partial3_add_eq (hdp 0 0) (hdp 1 1)]
      unfold div3 dot3 grad3
      rw [hi 0, hi 1, hi 2]
      change _ = _ + (u (toVec3 p) 0 * partial3 0 (div3 u) (toVec3 p) +
          u (toVec3 p) 1 * partial3 1 (div3 u) (toVec3 p) +
          u (toVec3 p) 2 * partial3 2 (div3 u) (toVec3 p))
      rw [hgk 0, hgk 1, hgk 2]
      simp [Fin.sum_univ_three]; ring
    rw [hdivF, show dot3 (u (toVec3 p)) (grad3 (div3 u) (toVec3 p)) = 0 by
      unfold dot3 grad3; rw [hdiv_p p hp 0, hdiv_p p hp 1, hdiv_p p hp 2]; ring, add_zero]
    simp [gradNormSq3, normSq3, dot3, curl3, Fin.sum_univ_three]; ring
  have hc_g : ContinuousOn (fun p ↦ gradNormSq3 u (toVec3 p)) (torusBox L) := by
    unfold gradNormSq3
    refine continuousOn_finsetSum _ fun k _ ↦ continuousOn_finsetSum _ fun i _ ↦ ?_
    exact (hc_grad k i).pow 2
  have hc_w : ContinuousOn (fun p ↦ normSq3 (curl3 u (toVec3 p))) (torusBox L) := by
    unfold normSq3 dot3 curl3
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    exact (((hc_grad 2 1).sub (hc_grad 1 2)).mul ((hc_grad 2 1).sub (hc_grad 1 2))).add
      (((hc_grad 0 2).sub (hc_grad 2 0)).mul ((hc_grad 0 2).sub (hc_grad 2 0))) |>.add
      (((hc_grad 1 0).sub (hc_grad 0 1)).mul ((hc_grad 1 0).sub (hc_grad 0 1)))
  have hsub : dissipation3 L u - torusIntegral3 L (fun x ↦ normSq3 (curl3 u x)) = 0 := by
    unfold dissipation3
    rw [← torusIntegral3_sub hc_g hc_w]
    rw [show torusIntegral3 L (fun x ↦ gradNormSq3 u x - normSq3 (curl3 u x)) =
        torusIntegral3 L (div3 F) by
      refine integral_congr_ae ?_
      filter_upwards [ae_mem_torusBox L] with p hp
      exact hpt p hp]
    exact hdiv_zero
  linarith

/-- **Exact Leray Kinetic Energy Identity for 3D Navier–Stokes on `𝕋³`**:
from `∂_t u + (u · ∇) u + ∇p = ν Δu` and `div u = 0`, proves directly:
**`d/dt (½ ∫_{𝕋³} ‖u(t, x)‖² dx) = -ν ∫_{𝕋³} |∇u(t, x)|² dx`** (see [temam1997], Chapter II). -/
@[main_result, cite temam1997 "Chapter II (3D Navier–Stokes Leray energy identity)"]
theorem ns3d_energy_identity_torus {L ν t δ : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ)
    {u : ℝ → Vec3 → Vec3} {p : ℝ → Vec3 → ℝ}
    (hu_cont : ∀ k : Fin 3, ContinuousOn (fun q : ℝ × Tri3 ↦ u q.1 (toVec3 q.2) k)
      (Icc (t - δ) (t + δ) ×ˢ torusBox L))
    (hut_cont : ∀ k : Fin 3, ContinuousOn
      (fun q : ℝ × Tri3 ↦
        -convect3 (u q.1 (toVec3 q.2)) (u q.1) (toVec3 q.2) k -
        grad3 (p q.1) (toVec3 q.2) k + ν * laplacian3 (u q.1) (toVec3 q.2) k)
      (Icc (t - δ) (t + δ) ×ˢ torusBox L))
    (hdu : ∀ q ∈ torusBox L, ∀ s ∈ Icc (t - δ) (t + δ), ∀ k : Fin 3,
      DifferentiableAt ℝ (fun y ↦ u s y k) (toVec3 q))
    (hdu2 : ∀ q ∈ torusBox L, ∀ k i : Fin 3,
      DifferentiableAt ℝ (partial3 i (fun y ↦ u t y k)) (toVec3 q))
    (hdp : ∀ q ∈ torusBox L, DifferentiableAt ℝ (p t) (toVec3 q))
    (hc_grad : ∀ k i : Fin 3,
      ContinuousOn (fun q ↦ partial3 i (fun y ↦ u t y k) (toVec3 q)) (torusBox L))
    (hc_lap : ∀ k i : Fin 3,
      ContinuousOn (fun q ↦ partial3 i (partial3 i (fun y ↦ u t y k)) (toVec3 q)) (torusBox L))
    (hc_gp : ∀ i : Fin 3, ContinuousOn (fun q ↦ partial3 i (p t) (toVec3 q)) (torusBox L))
    (hc_p : ContinuousOn (fun q ↦ p t (toVec3 q)) (torusBox L))
    (hper_u : ∀ s ∈ Icc (t - δ) (t + δ), IsPeriodicVec3 L (u s))
    (hper_p : IsPeriodic3 L (p t))
    (hper_du : ∀ k i : Fin 3, IsPeriodic3 L (partial3 i (fun y ↦ u t y k)))
    (hdiv : ∀ q ∈ torusBox L, div3 (u t) (toVec3 q) = 0)
    (hpde : ∀ q ∈ torusBox L, ∀ s ∈ Icc (t - δ) (t + δ), ∀ k : Fin 3,
      HasDerivAt (fun r ↦ u r (toVec3 q) k)
        (-convect3 (u s (toVec3 q)) (u s) (toVec3 q) k -
          grad3 (p s) (toVec3 q) k + ν * laplacian3 (u s) (toVec3 q) k) s) :
    HasDerivAt (fun s ↦ kineticEnergy3 L (u s)) (-ν * dissipation3 L (u t)) t := by
  let F : ℝ → Vec3 → ℝ := fun s x ↦ (1 / 2 : ℝ) * normSq3 (u s x)
  let ut : ℝ → Vec3 → Vec3 := fun s x k ↦
    -convect3 (u s x) (u s) x k - grad3 (p s) x k + ν * laplacian3 (u s) x k
  let F' : ℝ → Vec3 → ℝ := fun s x ↦ dot3 (ut s x) (u s x)
  have hF_cont : ContinuousOn (fun q : ℝ × Tri3 ↦ F q.1 (toVec3 q.2))
      (Icc (t - δ) (t + δ) ×ˢ torusBox L) := by
    dsimp [F, normSq3, dot3]
    exact continuousOn_const.mul ((((hu_cont 0).mul (hu_cont 0)).add
      ((hu_cont 1).mul (hu_cont 1))).add ((hu_cont 2).mul (hu_cont 2)))
  have hF'_cont : ContinuousOn (fun q : ℝ × Tri3 ↦ F' q.1 (toVec3 q.2))
      (Icc (t - δ) (t + δ) ×ˢ torusBox L) := by
    dsimp [F', dot3]
    exact (((hut_cont 0).mul (hu_cont 0)).add ((hut_cont 1).mul (hu_cont 1))).add
      ((hut_cont 2).mul (hu_cont 2))
  have hd_pt : ∀ q ∈ torusBox L, ∀ s ∈ Icc (t - δ) (t + δ),
      HasDerivAt (fun r ↦ F r (toVec3 q)) (F' s (toVec3 q)) s := fun q hq s hs ↦ by
    have h0 := (hpde q hq s hs 0).mul (hpde q hq s hs 0)
    have h1 := (hpde q hq s hs 1).mul (hpde q hq s hs 1)
    have h2 := (hpde q hq s hs 2).mul (hpde q hq s hs 2)
    have hsum := ((h0.add h1).add h2).const_mul (1 / 2 : ℝ)
    exact hsum.congr_deriv (by dsimp [F', dot3, ut]; ring)
  have hdt := hasDerivAt_torusIntegral3 hδ hF_cont hF'_cont hd_pt
  have hkin_eq : (fun s ↦ kineticEnergy3 L (u s)) = fun s ↦ torusIntegral3 L (F s) := by
    funext s; unfold kineticEnergy3 torusIntegral3 F; rw [integral_const_mul]
  rw [hkin_eq]
  refine hdt.congr_deriv ?_
  have ht_mem : t ∈ Icc (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  have hc_ut : ∀ k : Fin 3, ContinuousOn (fun q ↦ u t (toVec3 q) k) (torusBox L) := fun k ↦
    (hu_cont k).comp (continuous_const.prodMk continuous_id).continuousOn fun q hq ↦ ⟨ht_mem, hq⟩
  let flux : Vec3 → Vec3 := fun y k ↦ ((1 / 2 : ℝ) * normSq3 (u t y) + p t y) * u t y k
  have hflux_diff : ∀ q ∈ torusBox L, ∀ k : Fin 3,
      DifferentiableAt ℝ (fun y ↦ flux y k) (toVec3 q) := fun q hq k ↦ by
    have hsq : DifferentiableAt ℝ (fun y ↦ normSq3 (u t y)) (toVec3 q) :=
      (((hdu q hq t ht_mem 0).mul (hdu q hq t ht_mem 0)).add
        ((hdu q hq t ht_mem 1).mul (hdu q hq t ht_mem 1))).add
        ((hdu q hq t ht_mem 2).mul (hdu q hq t ht_mem 2))
    exact ((hsq.const_mul (1 / 2 : ℝ)).add (hdp q hq)).mul (hdu q hq t ht_mem k)
  have hflux_c : ∀ k : Fin 3,
      ContinuousOn (fun q ↦ partial3 k (fun y ↦ flux y k) (toVec3 q)) (torusBox L) := fun k ↦ by
    have hc_sq : ContinuousOn (fun q ↦ normSq3 (u t (toVec3 q))) (torusBox L) :=
      (((hc_ut 0).mul (hc_ut 0)).add ((hc_ut 1).mul (hc_ut 1))).add ((hc_ut 2).mul (hc_ut 2))
    have hc_dsq : ContinuousOn (fun q ↦ partial3 k (fun y ↦ normSq3 (u t y)) (toVec3 q))
        (torusBox L) := by
      refine (((continuousOn_const (c := (2 : ℝ))).mul (hc_ut 0)).mul (hc_grad 0 k) |>.add
        (((continuousOn_const (c := (2 : ℝ))).mul (hc_ut 1)).mul (hc_grad 1 k)) |>.add
        (((continuousOn_const (c := (2 : ℝ))).mul (hc_ut 2)).mul (hc_grad 2 k))).congr
        fun q hq ↦ ?_
      have hd0 := hdu q hq t ht_mem 0
      have hd1 := hdu q hq t ht_mem 1
      have hd2 := hdu q hq t ht_mem 2
      unfold normSq3 dot3
      rw [partial3_add_eq ((hd0.fun_mul hd0).fun_add (hd1.fun_mul hd1)) (hd2.fun_mul hd2),
          partial3_add_eq (hd0.fun_mul hd0) (hd1.fun_mul hd1),
          partial3_mul_eq hd0 hd0, partial3_mul_eq hd1 hd1, partial3_mul_eq hd2 hd2]
      dsimp only [Pi.mul_apply, Pi.add_apply]; ring
    refine ((((hc_dsq.const_mul (1 / 2 : ℝ)).add (hc_gp k)).mul (hc_ut k)).add
      (((hc_sq.const_mul (1 / 2 : ℝ)).add hc_p).mul (hc_grad k k))).congr fun q hq ↦ ?_
    have hsq : DifferentiableAt ℝ (fun y ↦ normSq3 (u t y)) (toVec3 q) :=
      (((hdu q hq t ht_mem 0).mul (hdu q hq t ht_mem 0)).add
        ((hdu q hq t ht_mem 1).mul (hdu q hq t ht_mem 1))).add
        ((hdu q hq t ht_mem 2).mul (hdu q hq t ht_mem 2))
    dsimp [flux]
    rw [partial3_mul_eq ((hsq.const_mul (1 / 2 : ℝ)).fun_add (hdp q hq)) (hdu q hq t ht_mem k),
        partial3_add_eq (hsq.const_mul (1 / 2 : ℝ)) (hdp q hq)]
    have hsc : partial3 k (fun y ↦ (1 / 2 : ℝ) * normSq3 (u t y)) (toVec3 q) =
        (1 / 2 : ℝ) * partial3 k (fun y ↦ normSq3 (u t y)) (toVec3 q) := by
      unfold partial3
      have hfd := (hsq.hasFDerivAt.const_mul (1 / 2 : ℝ)).fderiv
      simp only [hfd, smul_apply, smul_eq_mul]
    rw [hsc]; ring
  have hflux_per : IsPeriodicVec3 L flux := fun k x j ↦ by
    dsimp [flux, normSq3, dot3]
    have hp0 := hper_u t ht_mem 0 x j; have hp1 := hper_u t ht_mem 1 x j
    have hp2 := hper_u t ht_mem 2 x j; have hpk := hper_u t ht_mem k x j
    dsimp only at hp0 hp1 hp2 hpk
    rw [hp0, hp1, hp2, hpk, hper_p x j]
  have hdiv_flux_zero : torusIntegral3 L (div3 flux) = 0 :=
    torusIntegral3_div3_eq_zero hL hflux_diff hflux_c hflux_per
  have hpt_eq : ∀ q ∈ torusBox L,
      F' t (toVec3 q) =
        -div3 flux (toVec3 q) + ν * dot3 (laplacian3 (u t) (toVec3 q)) (u t (toVec3 q)) := by
    intro q hq
    have hd0 := hdu q hq t ht_mem 0
    have hd1 := hdu q hq t ht_mem 1
    have hd2 := hdu q hq t ht_mem 2
    have hdiv_f : div3 flux (toVec3 q) =
        dot3 (convect3 (u t (toVec3 q)) (u t) (toVec3 q)) (u t (toVec3 q)) +
        dot3 (grad3 (p t) (toVec3 q)) (u t (toVec3 q)) := by
      have hk : ∀ k : Fin 3,
          partial3 k (fun y ↦ flux y k) (toVec3 q) =
            (u t (toVec3 q) 0 * partial3 k (fun y ↦ u t y 0) (toVec3 q) +
             u t (toVec3 q) 1 * partial3 k (fun y ↦ u t y 1) (toVec3 q) +
             u t (toVec3 q) 2 * partial3 k (fun y ↦ u t y 2) (toVec3 q) +
             partial3 k (p t) (toVec3 q)) * u t (toVec3 q) k +
            ((1 / 2 : ℝ) * normSq3 (u t (toVec3 q)) + p t (toVec3 q)) *
              partial3 k (fun y ↦ u t y k) (toVec3 q) := fun k ↦ by
        have hsq : DifferentiableAt ℝ (fun y ↦ normSq3 (u t y)) (toVec3 q) :=
          ((hd0.mul hd0).add (hd1.mul hd1)).add (hd2.mul hd2)
        dsimp [flux]
        rw [partial3_mul_eq ((hsq.const_mul (1 / 2 : ℝ)).fun_add (hdp q hq)) (hdu q hq t ht_mem k),
            partial3_add_eq (hsq.const_mul (1 / 2 : ℝ)) (hdp q hq)]
        have hsc : partial3 k (fun y ↦ (1 / 2 : ℝ) * normSq3 (u t y)) (toVec3 q) =
            (1 / 2 : ℝ) * partial3 k (fun y ↦ normSq3 (u t y)) (toVec3 q) := by
          unfold partial3
          rw [(hsq.hasFDerivAt.const_mul (1 / 2 : ℝ)).fderiv, smul_apply, smul_eq_mul]
        have hdsq : partial3 k (fun y ↦ normSq3 (u t y)) (toVec3 q) =
            2 * (u t (toVec3 q) 0 * partial3 k (fun y ↦ u t y 0) (toVec3 q) +
                 u t (toVec3 q) 1 * partial3 k (fun y ↦ u t y 1) (toVec3 q) +
                 u t (toVec3 q) 2 * partial3 k (fun y ↦ u t y 2) (toVec3 q)) := by
          unfold normSq3 dot3
          rw [partial3_add_eq ((hd0.fun_mul hd0).fun_add (hd1.fun_mul hd1)) (hd2.fun_mul hd2),
              partial3_add_eq (hd0.fun_mul hd0) (hd1.fun_mul hd1),
              partial3_mul_eq hd0 hd0, partial3_mul_eq hd1 hd1, partial3_mul_eq hd2 hd2]
          ring
        rw [hsc, hdsq]; ring
      unfold div3 dot3 convect3 grad3
      rw [hk 0, hk 1, hk 2]
      have hd_zero := hdiv q hq; dsimp only [div3] at hd_zero
      have h := hd_zero; ring_nf at h ⊢
      linear_combination ((1 / 2 : ℝ) * normSq3 (u t (toVec3 q)) + p t (toVec3 q)) * h
    rw [hdiv_f]
    dsimp [F', ut, dot3]; ring
  have hc_divf : ContinuousOn (fun q ↦ -div3 flux (toVec3 q)) (torusBox L) :=
    (((hflux_c 0).add (hflux_c 1)).add (hflux_c 2)).neg
  have hc_lapd : ContinuousOn (fun q ↦ ν * dot3 (laplacian3 (u t) (toVec3 q)) (u t (toVec3 q)))
      (torusBox L) := by
    refine continuousOn_const.mul ?_
    unfold dot3 laplacian3
    exact ((((hc_lap 0 0).add (hc_lap 0 1)).add (hc_lap 0 2)).mul (hc_ut 0)).add
      ((((hc_lap 1 0).add (hc_lap 1 1)).add (hc_lap 1 2)).mul (hc_ut 1)) |>.add
      ((((hc_lap 2 0).add (hc_lap 2 1)).add (hc_lap 2 2)).mul (hc_ut 2))
  rw [show torusIntegral3 L (F' t) =
      torusIntegral3 L (fun x ↦ -div3 flux x + ν * dot3 (laplacian3 (u t) x) (u t x)) by
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_torusBox L] with q hq
    exact hpt_eq q hq]
  rw [torusIntegral3_add hc_divf hc_lapd, torusIntegral3_neg, hdiv_flux_zero, neg_zero, zero_add,
      torusIntegral3_const_mul,
      torusIntegral3_lap3_dot_eq_neg_grad hL hdu2 (fun q hq k ↦ hdu q hq t ht_mem k)
        hc_ut hc_grad hc_grad hc_lap (hper_u t ht_mem) hper_du]
  have hdiss_eq : torusIntegral3 L (fun x ↦
        ∑ k : Fin 3, ∑ i : Fin 3,
          partial3 i (fun y ↦ u t y k) x * partial3 i (fun y ↦ u t y k) x) =
      dissipation3 L (u t) := by
    unfold dissipation3 gradNormSq3; congr 1; funext p
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ (sq _).symm
  rw [hdiss_eq]; ring

/-- **Exact 3D Enstrophy Balance Identity on `𝕋³`**:
for any smooth `L`-periodic solution of the 3D incompressible Navier–Stokes vorticity equation
`∂_t ω + (u · ∇) ω = (ω · ∇) u + ν Δω` (`div u = 0`, `ω = ∇ × u`), proves directly:
**`d/dt (½ ∫_{𝕋³} ‖ω‖² dx) = ∫_{𝕋³} ((ω · ∇) u) · ω dx - ν ∫_{𝕋³} |∇ω|² dx`**
(see [temam1997], Chapter II)! -/
@[main_result, cite temam1997 "Chapter II (3D Navier–Stokes enstrophy balance identity)"]
theorem ns3d_enstrophy_identity_torus {L ν t δ : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ)
    {u : ℝ → Vec3 → Vec3}
    (hu_cont : ∀ k : Fin 3, ContinuousOn (fun q : ℝ × Tri3 ↦ u q.1 (toVec3 q.2) k)
      (Icc (t - δ) (t + δ) ×ˢ torusBox L))
    (hω_cont : ∀ k : Fin 3, ContinuousOn (fun q : ℝ × Tri3 ↦ curl3 (u q.1) (toVec3 q.2) k)
      (Icc (t - δ) (t + δ) ×ˢ torusBox L))
    (hωt_cont : ∀ k : Fin 3, ContinuousOn
      (fun q : ℝ × Tri3 ↦
        -convect3 (u q.1 (toVec3 q.2)) (curl3 (u q.1)) (toVec3 q.2) k +
        convect3 (curl3 (u q.1) (toVec3 q.2)) (u q.1) (toVec3 q.2) k +
        ν * laplacian3 (curl3 (u q.1)) (toVec3 q.2) k)
      (Icc (t - δ) (t + δ) ×ˢ torusBox L))
    (hdu : ∀ q ∈ torusBox L, ∀ k : Fin 3, DifferentiableAt ℝ (fun y ↦ u t y k) (toVec3 q))
    (hdω : ∀ q ∈ torusBox L, ∀ k : Fin 3,
      DifferentiableAt ℝ (fun y ↦ curl3 (u t) y k) (toVec3 q))
    (hdω2 : ∀ q ∈ torusBox L, ∀ k i : Fin 3,
      DifferentiableAt ℝ (partial3 i (fun y ↦ curl3 (u t) y k)) (toVec3 q))
    (hc_grad_u : ∀ k i : Fin 3,
      ContinuousOn (fun q ↦ partial3 i (fun y ↦ u t y k) (toVec3 q)) (torusBox L))
    (hc_grad_ω : ∀ k i : Fin 3,
      ContinuousOn (fun q ↦ partial3 i (fun y ↦ curl3 (u t) y k) (toVec3 q)) (torusBox L))
    (hc_lap_ω : ∀ k i : Fin 3,
      ContinuousOn (fun q ↦ partial3 i (partial3 i (fun y ↦ curl3 (u t) y k)) (toVec3 q))
        (torusBox L))
    (hper_u : IsPeriodicVec3 L (u t))
    (hper_ω : IsPeriodicVec3 L (curl3 (u t)))
    (hper_dω : ∀ k i : Fin 3, IsPeriodic3 L (partial3 i (fun y ↦ curl3 (u t) y k)))
    (hdiv_u : ∀ q ∈ torusBox L, div3 (u t) (toVec3 q) = 0)
    (hvort_pde : ∀ q ∈ torusBox L, ∀ s ∈ Icc (t - δ) (t + δ), ∀ k : Fin 3,
      HasDerivAt (fun r ↦ curl3 (u r) (toVec3 q) k)
        (-convect3 (u s (toVec3 q)) (curl3 (u s)) (toVec3 q) k +
          convect3 (curl3 (u s) (toVec3 q)) (u s) (toVec3 q) k +
          ν * laplacian3 (curl3 (u s)) (toVec3 q) k) s) :
    HasDerivAt (fun s ↦ enstrophy3 L (u s))
      (torusIntegral3 L (fun x ↦ dot3 (convect3 (curl3 (u t) x) (u t) x) (curl3 (u t) x)) -
        ν * higherDissipation3 L (u t)) t := by
  let ω := fun s ↦ curl3 (u s)
  let ωt : ℝ → Vec3 → Vec3 := fun s x k ↦
    -convect3 (u s x) (ω s) x k + convect3 (ω s x) (u s) x k + ν * laplacian3 (ω s) x k
  let F : ℝ → Vec3 → ℝ := fun s x ↦ (1 / 2 : ℝ) * normSq3 (ω s x)
  let F' : ℝ → Vec3 → ℝ := fun s x ↦ dot3 (ωt s x) (ω s x)
  have hF_cont : ContinuousOn (fun q : ℝ × Tri3 ↦ F q.1 (toVec3 q.2))
      (Icc (t - δ) (t + δ) ×ˢ torusBox L) := by
    dsimp [F, normSq3, dot3]
    exact continuousOn_const.mul ((((hω_cont 0).mul (hω_cont 0)).add
      ((hω_cont 1).mul (hω_cont 1))).add ((hω_cont 2).mul (hω_cont 2)))
  have hF'_cont : ContinuousOn (fun q : ℝ × Tri3 ↦ F' q.1 (toVec3 q.2))
      (Icc (t - δ) (t + δ) ×ˢ torusBox L) := by
    dsimp [F', dot3]
    exact (((hωt_cont 0).mul (hω_cont 0)).add ((hωt_cont 1).mul (hω_cont 1))).add
      ((hωt_cont 2).mul (hω_cont 2))
  have hd_pt : ∀ q ∈ torusBox L, ∀ s ∈ Icc (t - δ) (t + δ),
      HasDerivAt (fun r ↦ F r (toVec3 q)) (F' s (toVec3 q)) s := fun q hq s hs ↦ by
    have h0 := (hvort_pde q hq s hs 0).mul (hvort_pde q hq s hs 0)
    have h1 := (hvort_pde q hq s hs 1).mul (hvort_pde q hq s hs 1)
    have h2 := (hvort_pde q hq s hs 2).mul (hvort_pde q hq s hs 2)
    exact (((h0.add h1).add h2).const_mul (1 / 2 : ℝ)).congr_deriv
      (by dsimp [F', dot3, ωt]; ring)
  have hdt := hasDerivAt_torusIntegral3 hδ hF_cont hF'_cont hd_pt
  have hen_eq : (fun s ↦ enstrophy3 L (u s)) = fun s ↦ torusIntegral3 L (F s) := by
    funext s; unfold enstrophy3 torusIntegral3 F; rw [integral_const_mul]
  rw [hen_eq]
  refine hdt.congr_deriv ?_
  have ht_mem : t ∈ Icc (t - δ) (t + δ) := ⟨by linarith, by linarith⟩
  have hc_ut : ∀ k : Fin 3, ContinuousOn (fun q ↦ u t (toVec3 q) k) (torusBox L) := fun k ↦
    (hu_cont k).comp (continuous_const.prodMk continuous_id).continuousOn fun q hq ↦ ⟨ht_mem, hq⟩
  have hc_ωt : ∀ k : Fin 3, ContinuousOn (fun q ↦ ω t (toVec3 q) k) (torusBox L) := fun k ↦
    (hω_cont k).comp (continuous_const.prodMk continuous_id).continuousOn fun q hq ↦ ⟨ht_mem, hq⟩
  let advFlux : Vec3 → Vec3 := fun y k ↦ (1 / 2 : ℝ) * normSq3 (ω t y) * u t y k
  have hadv_diff : ∀ q ∈ torusBox L, ∀ k : Fin 3,
      DifferentiableAt ℝ (fun y ↦ advFlux y k) (toVec3 q) := fun q hq k ↦ by
    have hsq : DifferentiableAt ℝ (fun y ↦ normSq3 (ω t y)) (toVec3 q) :=
      (((hdω q hq 0).mul (hdω q hq 0)).add ((hdω q hq 1).mul (hdω q hq 1))).add
        ((hdω q hq 2).mul (hdω q hq 2))
    exact (hsq.const_mul (1 / 2 : ℝ)).mul (hdu q hq k)
  have hadv_c : ∀ k : Fin 3,
      ContinuousOn (fun q ↦ partial3 k (fun y ↦ advFlux y k) (toVec3 q)) (torusBox L) := fun k ↦ by
    have hc_sq : ContinuousOn (fun q ↦ normSq3 (ω t (toVec3 q))) (torusBox L) :=
      (((hc_ωt 0).mul (hc_ωt 0)).add ((hc_ωt 1).mul (hc_ωt 1))).add ((hc_ωt 2).mul (hc_ωt 2))
    have hc_dsq : ContinuousOn (fun q ↦ partial3 k (fun y ↦ normSq3 (ω t y)) (toVec3 q))
        (torusBox L) := by
      refine (((continuousOn_const (c := (2 : ℝ))).mul (hc_ωt 0)).mul (hc_grad_ω 0 k) |>.add
        (((continuousOn_const (c := (2 : ℝ))).mul (hc_ωt 1)).mul (hc_grad_ω 1 k)) |>.add
        (((continuousOn_const (c := (2 : ℝ))).mul (hc_ωt 2)).mul (hc_grad_ω 2 k))).congr
        fun q hq ↦ ?_
      have hd0 := hdω q hq 0; have hd1 := hdω q hq 1; have hd2 := hdω q hq 2
      unfold normSq3 dot3
      rw [partial3_add_eq ((hd0.fun_mul hd0).fun_add (hd1.fun_mul hd1)) (hd2.fun_mul hd2),
          partial3_add_eq (hd0.fun_mul hd0) (hd1.fun_mul hd1),
          partial3_mul_eq hd0 hd0, partial3_mul_eq hd1 hd1, partial3_mul_eq hd2 hd2]
      dsimp only [Pi.mul_apply, Pi.add_apply]; ring
    refine (((hc_dsq.const_mul (1 / 2 : ℝ)).mul (hc_ut k)).add
      ((hc_sq.const_mul (1 / 2 : ℝ)).mul (hc_grad_u k k))).congr fun q hq ↦ ?_
    have hsq : DifferentiableAt ℝ (fun y ↦ normSq3 (ω t y)) (toVec3 q) :=
      (((hdω q hq 0).mul (hdω q hq 0)).add ((hdω q hq 1).mul (hdω q hq 1))).add
        ((hdω q hq 2).mul (hdω q hq 2))
    dsimp [advFlux]
    rw [partial3_mul_eq (hsq.const_mul (1 / 2 : ℝ)) (hdu q hq k)]
    have hsc : partial3 k (fun y ↦ (1 / 2 : ℝ) * normSq3 (ω t y)) (toVec3 q) =
        (1 / 2 : ℝ) * partial3 k (fun y ↦ normSq3 (ω t y)) (toVec3 q) := by
      unfold partial3
      rw [(hsq.hasFDerivAt.const_mul (1 / 2 : ℝ)).fderiv, smul_apply, smul_eq_mul]
    rw [hsc]; ring
  have hadv_per : IsPeriodicVec3 L advFlux := fun k x j ↦ by
    dsimp [advFlux, normSq3, dot3]
    have hω0 := hper_ω 0 x j; have hω1 := hper_ω 1 x j; have hω2 := hper_ω 2 x j
    have hu_k := hper_u k x j; dsimp only [ω] at hω0 hω1 hω2 hu_k ⊢
    rw [hω0, hω1, hω2, hu_k]
  have hadv_zero : torusIntegral3 L (div3 advFlux) = 0 :=
    torusIntegral3_div3_eq_zero hL hadv_diff hadv_c hadv_per
  have hpt_eq : ∀ q ∈ torusBox L,
      F' t (toVec3 q) =
        -div3 advFlux (toVec3 q) +
        dot3 (convect3 (ω t (toVec3 q)) (u t) (toVec3 q)) (ω t (toVec3 q)) +
        ν * dot3 (laplacian3 (ω t) (toVec3 q)) (ω t (toVec3 q)) := by
    intro q hq
    have hd0 := hdω q hq 0; have hd1 := hdω q hq 1; have hd2 := hdω q hq 2
    have hdiv_adv : div3 advFlux (toVec3 q) =
        dot3 (convect3 (u t (toVec3 q)) (ω t) (toVec3 q)) (ω t (toVec3 q)) := by
      have hk : ∀ k : Fin 3,
          partial3 k (fun y ↦ advFlux y k) (toVec3 q) =
            (ω t (toVec3 q) 0 * partial3 k (fun y ↦ ω t y 0) (toVec3 q) +
             ω t (toVec3 q) 1 * partial3 k (fun y ↦ ω t y 1) (toVec3 q) +
             ω t (toVec3 q) 2 * partial3 k (fun y ↦ ω t y 2) (toVec3 q)) * u t (toVec3 q) k +
            (1 / 2 : ℝ) * normSq3 (ω t (toVec3 q)) *
              partial3 k (fun y ↦ u t y k) (toVec3 q) := fun k ↦ by
        have hsq : DifferentiableAt ℝ (fun y ↦ normSq3 (ω t y)) (toVec3 q) :=
          ((hd0.mul hd0).add (hd1.mul hd1)).add (hd2.mul hd2)
        dsimp [advFlux]
        rw [partial3_mul_eq (hsq.const_mul (1 / 2 : ℝ)) (hdu q hq k)]
        have hsc : partial3 k (fun y ↦ (1 / 2 : ℝ) * normSq3 (ω t y)) (toVec3 q) =
            (1 / 2 : ℝ) * partial3 k (fun y ↦ normSq3 (ω t y)) (toVec3 q) := by
          unfold partial3
          rw [(hsq.hasFDerivAt.const_mul (1 / 2 : ℝ)).fderiv, smul_apply, smul_eq_mul]
        have hdsq : partial3 k (fun y ↦ normSq3 (ω t y)) (toVec3 q) =
            2 * (ω t (toVec3 q) 0 * partial3 k (fun y ↦ ω t y 0) (toVec3 q) +
                 ω t (toVec3 q) 1 * partial3 k (fun y ↦ ω t y 1) (toVec3 q) +
                 ω t (toVec3 q) 2 * partial3 k (fun y ↦ ω t y 2) (toVec3 q)) := by
          unfold normSq3 dot3
          rw [partial3_add_eq ((hd0.fun_mul hd0).fun_add (hd1.fun_mul hd1)) (hd2.fun_mul hd2),
              partial3_add_eq (hd0.fun_mul hd0) (hd1.fun_mul hd1),
              partial3_mul_eq hd0 hd0, partial3_mul_eq hd1 hd1, partial3_mul_eq hd2 hd2]
          ring
        rw [hsc, hdsq]; ring
      unfold div3 dot3 convect3
      rw [hk 0, hk 1, hk 2]
      have hd_zero := hdiv_u q hq; dsimp only [div3] at hd_zero
      have h := hd_zero; ring_nf at h ⊢
      linear_combination ((1 / 2 : ℝ) * normSq3 (ω t (toVec3 q))) * h
    rw [hdiv_adv]; dsimp [F', ωt, dot3]; ring
  have hc_diva : ContinuousOn (fun q ↦ -div3 advFlux (toVec3 q)) (torusBox L) :=
    (((hadv_c 0).add (hadv_c 1)).add (hadv_c 2)).neg
  have hc_str : ContinuousOn (fun q ↦
      dot3 (convect3 (ω t (toVec3 q)) (u t) (toVec3 q)) (ω t (toVec3 q))) (torusBox L) := by
    unfold dot3 convect3
    exact (((((hc_ωt 0).mul (hc_grad_u 0 0)).add ((hc_ωt 1).mul (hc_grad_u 0 1))).add
      ((hc_ωt 2).mul (hc_grad_u 0 2))).mul (hc_ωt 0)).add
      (((((hc_ωt 0).mul (hc_grad_u 1 0)).add ((hc_ωt 1).mul (hc_grad_u 1 1))).add
        ((hc_ωt 2).mul (hc_grad_u 1 2))).mul (hc_ωt 1)) |>.add
      (((((hc_ωt 0).mul (hc_grad_u 2 0)).add ((hc_ωt 1).mul (hc_grad_u 2 1))).add
        ((hc_ωt 2).mul (hc_grad_u 2 2))).mul (hc_ωt 2))
  have hc_lapd : ContinuousOn (fun q ↦ ν * dot3 (laplacian3 (ω t) (toVec3 q)) (ω t (toVec3 q)))
      (torusBox L) := by
    refine continuousOn_const.mul ?_
    unfold dot3 laplacian3
    exact ((((hc_lap_ω 0 0).add (hc_lap_ω 0 1)).add (hc_lap_ω 0 2)).mul (hc_ωt 0)).add
      ((((hc_lap_ω 1 0).add (hc_lap_ω 1 1)).add (hc_lap_ω 1 2)).mul (hc_ωt 1)) |>.add
      ((((hc_lap_ω 2 0).add (hc_lap_ω 2 1)).add (hc_lap_ω 2 2)).mul (hc_ωt 2))
  rw [show torusIntegral3 L (F' t) =
      torusIntegral3 L (fun x ↦ -div3 advFlux x +
        dot3 (convect3 (ω t x) (u t) x) (ω t x) + ν * dot3 (laplacian3 (ω t) x) (ω t x)) by
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_torusBox L] with q hq
    exact hpt_eq q hq]
  rw [torusIntegral3_add (hc_diva.add hc_str) hc_lapd, torusIntegral3_add hc_diva hc_str,
      torusIntegral3_neg, hadv_zero, neg_zero, zero_add, torusIntegral3_const_mul,
      torusIntegral3_lap3_dot_eq_neg_grad hL hdω2 hdω hc_ωt hc_grad_ω hc_grad_ω hc_lap_ω
        hper_ω hper_dω]
  have hdiss_eq : torusIntegral3 L (fun x ↦
        ∑ k : Fin 3, ∑ i : Fin 3,
          partial3 i (fun y ↦ ω t y k) x * partial3 i (fun y ↦ ω t y k) x) =
      higherDissipation3 L (u t) := by
    unfold higherDissipation3 gradNormSq3; congr 1; funext p
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ (sq _).symm
  rw [hdiss_eq]; ring

/-! ### Part 5: 3D Sobolev `H¹(𝕋³) ↪ L⁶(𝕋³)`, Gagliardo–Nirenberg, BKM & Prodi–Serrin -/

private lemma torusIntegral3_holder {L p q : ℝ} (hpq : p.HolderConjugate q) {f g : Vec3 → ℝ}
    (hf : ContinuousOn (fun r ↦ f (toVec3 r)) (torusBox L))
    (hg : ContinuousOn (fun r ↦ g (toVec3 r)) (torusBox L))
    (hf_nn : ∀ r ∈ torusBox L, 0 ≤ f (toVec3 r))
    (hg_nn : ∀ r ∈ torusBox L, 0 ≤ g (toVec3 r)) :
    torusIntegral3 L (fun x ↦ f x * g x) ≤
      (torusIntegral3 L (fun x ↦ f x ^ p)) ^ (1 / p) *
      (torusIntegral3 L (fun x ↦ g x ^ q)) ^ (1 / q) := by
  refine integral_mul_le_Lp_mul_Lq_of_nonneg hpq ?_ ?_
    (memLp_torusMeas_of_continuousOn hf) (memLp_torusMeas_of_continuousOn hg)
  · filter_upwards [ae_mem_torusBox L] with r hr; exact hf_nn r hr
  · filter_upwards [ae_mem_torusBox L] with r hr; exact hg_nn r hr

private lemma torusIntegral3_cs {L : ℝ} {f g : Vec3 → ℝ}
    (hf : ContinuousOn (fun r ↦ f (toVec3 r)) (torusBox L))
    (hg : ContinuousOn (fun r ↦ g (toVec3 r)) (torusBox L))
    (hf_nn : ∀ r ∈ torusBox L, 0 ≤ f (toVec3 r))
    (hg_nn : ∀ r ∈ torusBox L, 0 ≤ g (toVec3 r)) :
    torusIntegral3 L (fun x ↦ f x * g x) ≤
      Real.sqrt (torusIntegral3 L (fun x ↦ f x ^ 2)) *
      Real.sqrt (torusIntegral3 L (fun x ↦ g x ^ 2)) := by
  have h22 : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have h := torusIntegral3_holder h22 hf hg hf_nn hg_nn
  simpa only [show ∀ x : ℝ, x ^ (2 : ℝ) = x ^ (2 : ℕ) from fun x ↦ by norm_cast,
    Real.sqrt_eq_rpow] using h

/-- 3D Loomis–Whitney inequality on `[0, L]³` (proved via three Cauchy–Schwarz steps). -/
private lemma loomis_whitney_3d {L : ℝ} (_hL : 0 ≤ L) {a b c : ℝ × ℝ → ℝ}
    (ha_c : ContinuousOn a (Icc 0 L ×ˢ Icc 0 L))
    (hb_c : ContinuousOn b (Icc 0 L ×ˢ Icc 0 L))
    (hc_c : ContinuousOn c (Icc 0 L ×ˢ Icc 0 L))
    (ha_nn : ∀ q ∈ Icc 0 L ×ˢ Icc 0 L, 0 ≤ a q)
    (hb_nn : ∀ q ∈ Icc 0 L ×ˢ Icc 0 L, 0 ≤ b q)
    (hc_nn : ∀ q ∈ Icc 0 L ×ˢ Icc 0 L, 0 ≤ c q) :
    ∫ p : Tri3, Real.sqrt (a (p.2.1, p.2.2)) * Real.sqrt (b (p.1, p.2.2)) *
        Real.sqrt (c (p.1, p.2.1)) ∂torusMeas L ≤
      Real.sqrt (∫ q : ℝ × ℝ, a q ∂(volume.restrict (Ioc 0 L)).prod (volume.restrict (Ioc 0 L))) *
      Real.sqrt (∫ q : ℝ × ℝ, b q ∂(volume.restrict (Ioc 0 L)).prod (volume.restrict (Ioc 0 L))) *
      Real.sqrt (∫ q : ℝ × ℝ, c q ∂(volume.restrict (Ioc 0 L)).prod (volume.restrict (Ioc 0 L))) :=
by
  set μ : Measure ℝ := volume.restrict (Ioc 0 L)
  have : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have h22 : (2 : ℝ).HolderConjugate 2 := Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hcs1d : ∀ {f g : ℝ → ℝ}, ContinuousOn f (Icc 0 L) → ContinuousOn g (Icc 0 L) →
      (∀ x ∈ Icc 0 L, 0 ≤ f x) → (∀ x ∈ Icc 0 L, 0 ≤ g x) →
      ∫ x, f x * g x ∂μ ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) :=
    fun {f g} hf hg hfn hgn ↦ by
      have hm1 : MemLp f (ENNReal.ofReal 2) μ := by
        obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
        refine MemLp.of_bound
          ((hf.integrableOn_compact isCompact_Icc).mono_set
            Ioc_subset_Icc_self).aestronglyMeasurable
          C ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        exact hC x (Ioc_subset_Icc_self hx)
      have hm2 : MemLp g (ENNReal.ofReal 2) μ := by
        obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
        refine MemLp.of_bound
          ((hg.integrableOn_compact isCompact_Icc).mono_set
            Ioc_subset_Icc_self).aestronglyMeasurable
          C ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        exact hC x (Ioc_subset_Icc_self hx)
      have h := integral_mul_le_Lp_mul_Lq_of_nonneg h22
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
            exact hfn x (Ioc_subset_Icc_self hx))
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
            exact hgn x (Ioc_subset_Icc_self hx)) hm1 hm2
      simpa only [show ∀ x : ℝ, x ^ (2 : ℝ) = x ^ (2 : ℕ) from fun x ↦ by norm_cast,
        Real.sqrt_eq_rpow] using h
  have hsq_eq : ∀ {x : ℝ}, 0 ≤ x → Real.sqrt x ^ 2 = x := fun hx ↦ Real.sq_sqrt hx
  have hA_c : ContinuousOn (fun y : ℝ ↦ ∫ z : ℝ, a (y, z) ∂μ) (Icc 0 L) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn ha_c
    refine continuousOn_of_dominated (bound := fun _ ↦ C) ?_ ?_ (integrable_const C) ?_
    · intro y hy
      exact ((ha_c.comp (continuous_const.prodMk continuous_id).continuousOn
        fun z hz ↦ ⟨hy, hz⟩).integrableOn_compact isCompact_Icc |>.mono_set
        Ioc_subset_Icc_self).aestronglyMeasurable
    · intro y hy
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      exact hC (y, z) ⟨hy, Ioc_subset_Icc_self hz⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      exact ha_c.comp (continuous_id.prodMk continuous_const).continuousOn
        fun y hy ↦ ⟨hy, Ioc_subset_Icc_self hz⟩
  have hB_c : ContinuousOn (fun x : ℝ ↦ ∫ z : ℝ, b (x, z) ∂μ) (Icc 0 L) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hb_c
    refine continuousOn_of_dominated (bound := fun _ ↦ C) ?_ ?_ (integrable_const C) ?_
    · intro x hx
      exact ((hb_c.comp (continuous_const.prodMk continuous_id).continuousOn
        fun z hz ↦ ⟨hx, hz⟩).integrableOn_compact isCompact_Icc |>.mono_set
        Ioc_subset_Icc_self).aestronglyMeasurable
    · intro x hx
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      exact hC (x, z) ⟨hx, Ioc_subset_Icc_self hz⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      exact hb_c.comp (continuous_id.prodMk continuous_const).continuousOn
        fun x hx ↦ ⟨hx, Ioc_subset_Icc_self hz⟩
  have hC_c : ContinuousOn (fun x : ℝ ↦ ∫ y : ℝ, c (x, y) ∂μ) (Icc 0 L) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc_c
    refine continuousOn_of_dominated (bound := fun _ ↦ C) ?_ ?_ (integrable_const C) ?_
    · intro x hx
      exact ((hc_c.comp (continuous_const.prodMk continuous_id).continuousOn
        fun y hy ↦ ⟨hx, hy⟩).integrableOn_compact isCompact_Icc |>.mono_set
        Ioc_subset_Icc_self).aestronglyMeasurable
    · intro x hx
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact hC (x, y) ⟨hx, Ioc_subset_Icc_self hy⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact hc_c.comp (continuous_id.prodMk continuous_const).continuousOn
        fun x hx ↦ ⟨hx, Ioc_subset_Icc_self hy⟩
  have hint_a : Integrable a (μ.prod μ) := by
    rw [Measure.prod_restrict]
    exact (ha_c.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hint_b : Integrable b (μ.prod μ) := by
    rw [Measure.prod_restrict]
    exact (hb_c.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hint_c : Integrable c (μ.prod μ) := by
    rw [Measure.prod_restrict]
    exact (hc_c.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hint_all : Integrable (fun p : Tri3 ↦ Real.sqrt (a (p.2.1, p.2.2)) *
      Real.sqrt (b (p.1, p.2.2)) * Real.sqrt (c (p.1, p.2.1))) (torusMeas L) := by
    rw [torusMeas_eq_restrict]
    have hc_all : ContinuousOn (fun p : Tri3 ↦ Real.sqrt (a (p.2.1, p.2.2)) *
        Real.sqrt (b (p.1, p.2.2)) * Real.sqrt (c (p.1, p.2.1))) (torusBox L) :=
      ((Real.continuous_sqrt.comp_continuousOn
          (ha_c.comp continuous_snd.continuousOn fun p hp ↦ hp.2)).mul
        (Real.continuous_sqrt.comp_continuousOn
          (hb_c.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
            fun p hp ↦ ⟨hp.1, hp.2.2⟩))).mul
        (Real.continuous_sqrt.comp_continuousOn
          (hc_c.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
            fun p hp ↦ ⟨hp.1, hp.2.1⟩))
    exact (hc_all.integrableOn_compact (isCompact_torusBox L)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))
  have hA_nn : ∀ y ∈ Icc 0 L, 0 ≤ ∫ z : ℝ, a (y, z) ∂μ := fun y hy ↦
    integral_nonneg_of_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      exact ha_nn (y, z) ⟨hy, Ioc_subset_Icc_self hz⟩)
  have hB_nn : ∀ x ∈ Icc 0 L, 0 ≤ ∫ z : ℝ, b (x, z) ∂μ := fun x hx ↦
    integral_nonneg_of_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      exact hb_nn (x, z) ⟨hx, Ioc_subset_Icc_self hz⟩)
  have hC_nn : ∀ x ∈ Icc 0 L, 0 ≤ ∫ y : ℝ, c (x, y) ∂μ := fun x hx ↦
    integral_nonneg_of_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact hc_nn (x, y) ⟨hx, Ioc_subset_Icc_self hy⟩)
  have hstep1 : ∀ x ∈ Ioc 0 L, ∀ y ∈ Ioc 0 L,
      ∫ z : ℝ, Real.sqrt (a (y, z)) * Real.sqrt (b (x, z)) * Real.sqrt (c (x, y)) ∂μ ≤
        Real.sqrt (c (x, y)) * Real.sqrt (∫ z, a (y, z) ∂μ) * Real.sqrt (∫ z, b (x, z) ∂μ) :=
    fun x hx y hy ↦ by
      have heq : (fun z : ℝ ↦ Real.sqrt (a (y, z)) * Real.sqrt (b (x, z)) * Real.sqrt (c (x, y))) =
          fun z : ℝ ↦ Real.sqrt (c (x, y)) * (Real.sqrt (a (y, z)) * Real.sqrt (b (x, z))) := by
        funext z; ring
      rw [heq, integral_const_mul]
      have hcs := hcs1d
        (Real.continuous_sqrt.comp_continuousOn
          (ha_c.comp (continuous_const.prodMk continuous_id).continuousOn
            fun z hz ↦ ⟨Ioc_subset_Icc_self hy, hz⟩))
        (Real.continuous_sqrt.comp_continuousOn
          (hb_c.comp (continuous_const.prodMk continuous_id).continuousOn
            fun z hz ↦ ⟨Ioc_subset_Icc_self hx, hz⟩))
        (fun _ _ ↦ Real.sqrt_nonneg _) (fun _ _ ↦ Real.sqrt_nonneg _)
      have hae1 : ∫ z, Real.sqrt (a (y, z)) ^ 2 ∂μ = ∫ z, a (y, z) ∂μ :=
        integral_congr_ae (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
          exact hsq_eq (ha_nn (y, z) ⟨Ioc_subset_Icc_self hy, Ioc_subset_Icc_self hz⟩))
      have hae2 : ∫ z, Real.sqrt (b (x, z)) ^ 2 ∂μ = ∫ z, b (x, z) ∂μ :=
        integral_congr_ae (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
          exact hsq_eq (hb_nn (x, z) ⟨Ioc_subset_Icc_self hx, Ioc_subset_Icc_self hz⟩))
      dsimp only [Function.comp_def, id_eq] at hcs; rw [hae1, hae2] at hcs
      calc Real.sqrt (c (x, y)) * ∫ z, Real.sqrt (a (y, z)) * Real.sqrt (b (x, z)) ∂μ
          ≤ Real.sqrt (c (x, y)) *
              (Real.sqrt (∫ z, a (y, z) ∂μ) * Real.sqrt (∫ z, b (x, z) ∂μ)) :=
            mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg _)
        _ = _ := by ring
  have hstep2 : ∀ x ∈ Ioc 0 L,
      ∫ y : ℝ, Real.sqrt (c (x, y)) * Real.sqrt (∫ z, a (y, z) ∂μ) *
          Real.sqrt (∫ z, b (x, z) ∂μ) ∂μ ≤
        Real.sqrt (∫ q, a q ∂μ.prod μ) * Real.sqrt (∫ z, b (x, z) ∂μ) *
          Real.sqrt (∫ y, c (x, y) ∂μ) :=
    fun x hx ↦ by
      have heq : (fun y : ℝ ↦ Real.sqrt (c (x, y)) * Real.sqrt (∫ z, a (y, z) ∂μ) *
            Real.sqrt (∫ z, b (x, z) ∂μ)) =
          fun y : ℝ ↦ Real.sqrt (∫ z, b (x, z) ∂μ) *
            (Real.sqrt (∫ z, a (y, z) ∂μ) * Real.sqrt (c (x, y))) := by
        funext y; ring
      rw [heq, integral_const_mul]
      have hcs := hcs1d (Real.continuous_sqrt.comp_continuousOn hA_c)
        (Real.continuous_sqrt.comp_continuousOn
          (hc_c.comp (continuous_const.prodMk continuous_id).continuousOn
            fun y hy ↦ ⟨Ioc_subset_Icc_self hx, hy⟩))
        (fun _ _ ↦ Real.sqrt_nonneg _) (fun _ _ ↦ Real.sqrt_nonneg _)
      have hae1 : ∫ y, Real.sqrt (∫ z, a (y, z) ∂μ) ^ 2 ∂μ = ∫ q, a q ∂μ.prod μ := by
        rw [integral_prod a hint_a]
        exact integral_congr_ae (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
          exact hsq_eq (hA_nn y (Ioc_subset_Icc_self hy)))
      have hae2 : ∫ y, Real.sqrt (c (x, y)) ^ 2 ∂μ = ∫ y, c (x, y) ∂μ :=
        integral_congr_ae (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
          exact hsq_eq (hc_nn (x, y) ⟨Ioc_subset_Icc_self hx, Ioc_subset_Icc_self hy⟩))
      dsimp only [Function.comp_def, id_eq] at hcs; rw [hae1, hae2] at hcs
      calc Real.sqrt (∫ z, b (x, z) ∂μ) *
              ∫ y, Real.sqrt (∫ z, a (y, z) ∂μ) * Real.sqrt (c (x, y)) ∂μ
          ≤ Real.sqrt (∫ z, b (x, z) ∂μ) *
              (Real.sqrt (∫ q, a q ∂μ.prod μ) * Real.sqrt (∫ y, c (x, y) ∂μ)) :=
            mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg _)
        _ = _ := by ring
  have hstep3 :
      ∫ x : ℝ, Real.sqrt (∫ q, a q ∂μ.prod μ) * Real.sqrt (∫ z, b (x, z) ∂μ) *
          Real.sqrt (∫ y, c (x, y) ∂μ) ∂μ ≤
        Real.sqrt (∫ q, a q ∂μ.prod μ) * Real.sqrt (∫ q, b q ∂μ.prod μ) *
          Real.sqrt (∫ q, c q ∂μ.prod μ) := by
    have heq : (fun x : ℝ ↦ Real.sqrt (∫ q, a q ∂μ.prod μ) * Real.sqrt (∫ z, b (x, z) ∂μ) *
          Real.sqrt (∫ y, c (x, y) ∂μ)) =
        fun x : ℝ ↦ Real.sqrt (∫ q, a q ∂μ.prod μ) *
          (Real.sqrt (∫ z, b (x, z) ∂μ) * Real.sqrt (∫ y, c (x, y) ∂μ)) := by
      funext x; ring
    rw [heq, integral_const_mul]
    have hcs := hcs1d (Real.continuous_sqrt.comp_continuousOn hB_c)
      (Real.continuous_sqrt.comp_continuousOn hC_c)
      (fun _ _ ↦ Real.sqrt_nonneg _) (fun _ _ ↦ Real.sqrt_nonneg _)
    have hae1 : ∫ x, Real.sqrt (∫ z, b (x, z) ∂μ) ^ 2 ∂μ = ∫ q, b q ∂μ.prod μ := by
      rw [integral_prod b hint_b]
      exact integral_congr_ae (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        exact hsq_eq (hB_nn x (Ioc_subset_Icc_self hx)))
    have hae2 : ∫ x, Real.sqrt (∫ y, c (x, y) ∂μ) ^ 2 ∂μ = ∫ q, c q ∂μ.prod μ := by
      rw [integral_prod c hint_c]
      exact integral_congr_ae (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        exact hsq_eq (hC_nn x (Ioc_subset_Icc_self hx)))
    dsimp only [Function.comp_def] at hcs; rw [hae1, hae2] at hcs
    calc Real.sqrt (∫ q, a q ∂μ.prod μ) *
            ∫ x, Real.sqrt (∫ z, b (x, z) ∂μ) * Real.sqrt (∫ y, c (x, y) ∂μ) ∂μ
        ≤ Real.sqrt (∫ q, a q ∂μ.prod μ) *
            (Real.sqrt (∫ q, b q ∂μ.prod μ) * Real.sqrt (∫ q, c q ∂μ.prod μ)) :=
          mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg _)
      _ = _ := by ring
  change ∫ p : Tri3, Real.sqrt (a (p.2.1, p.2.2)) * Real.sqrt (b (p.1, p.2.2)) *
      Real.sqrt (c (p.1, p.2.1)) ∂μ.prod (μ.prod μ) ≤ _
  rw [integral_prod _ hint_all]
  have hi_mid : Integrable (fun x : ℝ ↦ Real.sqrt (∫ q, a q ∂μ.prod μ) *
      Real.sqrt (∫ z, b (x, z) ∂μ) * Real.sqrt (∫ y, c (x, y) ∂μ)) μ := by
    refine (((continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn hB_c)).mul
      (Real.continuous_sqrt.comp_continuousOn hC_c)).integrableOn_compact isCompact_Icc).mono_set
      Ioc_subset_Icc_self
  have hi_lhs : Integrable (fun x : ℝ ↦ ∫ q : ℝ × ℝ, Real.sqrt (a (q.1, q.2)) *
      Real.sqrt (b (x, q.2)) * Real.sqrt (c (x, q.1)) ∂μ.prod μ) μ := hint_all.integral_prod_left
  refine (integral_mono_ae hi_lhs hi_mid ?_).trans hstep3
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hint_yz : Integrable (fun q : ℝ × ℝ ↦ Real.sqrt (a (q.1, q.2)) *
      Real.sqrt (b (x, q.2)) * Real.sqrt (c (x, q.1))) (μ.prod μ) := by
    rw [Measure.prod_restrict]
    have hc_yz : ContinuousOn (fun q : ℝ × ℝ ↦ Real.sqrt (a (q.1, q.2)) *
        Real.sqrt (b (x, q.2)) * Real.sqrt (c (x, q.1))) (Icc 0 L ×ˢ Icc 0 L) :=
      ((Real.continuous_sqrt.comp_continuousOn ha_c).mul
        (Real.continuous_sqrt.comp_continuousOn
          (hb_c.comp (continuous_const.prodMk continuous_snd).continuousOn
            fun q hq ↦ ⟨Ioc_subset_Icc_self hx, hq.2⟩))).mul
        (Real.continuous_sqrt.comp_continuousOn
          (hc_c.comp (continuous_const.prodMk continuous_fst).continuousOn
            fun q hq ↦ ⟨Ioc_subset_Icc_self hx, hq.1⟩))
    exact (hc_yz.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [integral_prod _ hint_yz]
  have hi_y2 : Integrable (fun y : ℝ ↦ Real.sqrt (c (x, y)) * Real.sqrt (∫ z, a (y, z) ∂μ) *
      Real.sqrt (∫ z, b (x, z) ∂μ)) μ := by
    have hc_y : ContinuousOn (fun y : ℝ ↦ Real.sqrt (c (x, y)) * Real.sqrt (∫ z, a (y, z) ∂μ) *
        Real.sqrt (∫ z, b (x, z) ∂μ)) (Icc 0 L) :=
      ((Real.continuous_sqrt.comp_continuousOn
          (hc_c.comp (continuous_const.prodMk continuous_id).continuousOn
            fun y hy ↦ ⟨Ioc_subset_Icc_self hx, hy⟩)).mul
        (Real.continuous_sqrt.comp_continuousOn hA_c)).mul continuousOn_const
    exact (hc_y.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  refine (integral_mono_ae hint_yz.integral_prod_left hi_y2 ?_).trans (hstep2 x hx)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  exact hstep1 x hx y hy

/-- 1D line bound for `g(x)^2 = f(x)^4` on `[0, L]`:
`f(x)^4 ≤ L⁻¹ ∫₀^L f⁴ + 4 ∫₀^L |f|³ |∂_i f|`. -/
private lemma pow4_le_line_bound {L : ℝ} (hL : 0 < L) {i : Fin 3} {f : Vec3 → ℝ}
    {x : Vec3} (hx : x i ∈ Icc 0 L)
    (hd : ∀ s ∈ Icc 0 L, DifferentiableAt ℝ f (Function.update x i s))
    (hc : ContinuousOn (fun s ↦ f (Function.update x i s)) (Icc 0 L))
    (hcp : ContinuousOn (fun s ↦ partial3 i f (Function.update x i s)) (Icc 0 L)) :
    f x ^ 4 ≤ L⁻¹ * (∫ s in (0 : ℝ)..L, f (Function.update x i s) ^ 4) +
      4 * ∫ s in (0 : ℝ)..L, |f (Function.update x i s)| ^ 3 *
        |partial3 i f (Function.update x i s)| := by
  let g : ℝ → ℝ := fun s ↦ f (Function.update x i s) ^ 4
  have hg_cont : ContinuousOn g (Icc 0 L) := hc.pow 4
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, le_rfl, hL.le⟩ hg_cont
  have hmin_le : g s₀ ≤ L⁻¹ * ∫ s in (0 : ℝ)..L, g s := by
    have h1 : L * g s₀ ≤ ∫ s in (0 : ℝ)..L, g s := by
      have hc0 : ∫ _s in (0 : ℝ)..L, g s₀ = L * g s₀ := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      rw [← hc0]
      exact intervalIntegral.integral_mono_on hL.le intervalIntegrable_const
        (hg_cont.intervalIntegrable_of_Icc hL.le) fun s hs ↦ hmin hs
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hL.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul] at h2
  have hg_d : ∀ s ∈ Icc 0 L,
      HasDerivAt g (4 * f (Function.update x i s) ^ 3 * partial3 i f (Function.update x i s)) s :=
    fun s hs ↦ by
      have hf' : HasDerivAt (fun r ↦ f (Function.update x i r))
          (partial3 i f (Function.update x i s)) s := by
        have h := hasDerivAt_update_partial3 (i := i) (f := f)
          (x := Function.update x i s) (hd s hs)
        simpa [Function.update_idem, Function.update_self] using h
      exact (hf'.pow 4).congr_deriv (by ring)
  have hdiff_c : ContinuousOn (fun s ↦
      4 * f (Function.update x i s) ^ 3 * partial3 i f (Function.update x i s)) (Icc 0 L) :=
    (continuousOn_const.mul (hc.pow 3)).mul hcp
  have hftc_le : g (x i) - g s₀ ≤
      4 * ∫ s in (0 : ℝ)..L, |f (Function.update x i s)| ^ 3 *
        |partial3 i f (Function.update x i s)| := by
    have hbd_fn : ∀ s ∈ Icc 0 L,
        |4 * f (Function.update x i s) ^ 3 * partial3 i f (Function.update x i s)| ≤
          4 * (|f (Function.update x i s)| ^ 3 * |partial3 i f (Function.update x i s)|) :=
      fun s _ ↦ by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_pow, mul_assoc]
    have hdom_c : ContinuousOn (fun s ↦
        |f (Function.update x i s)| ^ 3 * |partial3 i f (Function.update x i s)|) (Icc 0 L) :=
      (hc.abs.pow 3).mul hcp.abs
    by_cases hle : s₀ ≤ x i
    · have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ hg_d s (by
          rw [uIcc_of_le hle] at hs; exact ⟨hs₀.1.trans hs.1, hs.2.trans hx.2⟩))
        ((hdiff_c.mono fun s hs ↦ ⟨hs₀.1.trans hs.1, hs.2.trans hx.2⟩).intervalIntegrable_of_Icc
          hle)
      rw [← hftc]
      calc ∫ s in s₀..x i, 4 * f (Function.update x i s) ^ 3 * partial3 i f (Function.update x i s)
          ≤ ∫ s in s₀..x i,
              4 * (|f (Function.update x i s)| ^ 3 * |partial3 i f (Function.update x i s)|) :=
            intervalIntegral.integral_mono_on hle
              ((hdiff_c.mono fun s hs ↦
                ⟨hs₀.1.trans hs.1, hs.2.trans hx.2⟩).intervalIntegrable_of_Icc
                hle)
              ((continuousOn_const.mul (hdom_c.mono fun s hs ↦
                ⟨hs₀.1.trans hs.1, hs.2.trans hx.2⟩)).intervalIntegrable_of_Icc hle)
              fun s hs ↦ (le_abs_self _).trans (hbd_fn s ⟨hs₀.1.trans hs.1, hs.2.trans hx.2⟩)
        _ ≤ ∫ s in (0 : ℝ)..L,
              4 * (|f (Function.update x i s)| ^ 3 * |partial3 i f (Function.update x i s)|) := by
            refine intervalIntegral.integral_mono_interval hs₀.1 hle hx.2 ?_
              ((continuousOn_const.mul hdom_c).intervalIntegrable_of_Icc hL.le)
            filter_upwards with s; positivity
        _ = 4 * ∫ s in (0 : ℝ)..L,
              |f (Function.update x i s)| ^ 3 * |partial3 i f (Function.update x i s)| :=
            intervalIntegral.integral_const_mul 4 _
    · have hge : x i ≤ s₀ := le_of_not_ge hle
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs ↦ hg_d s (by
          rw [uIcc_of_le hge] at hs; exact ⟨hx.1.trans hs.1, hs.2.trans hs₀.2⟩))
        ((hdiff_c.mono fun s hs ↦ ⟨hx.1.trans hs.1, hs.2.trans hs₀.2⟩).intervalIntegrable_of_Icc
          hge)
      have hneg : g (x i) - g s₀ =
          -∫ s in x i..s₀,
            4 * f (Function.update x i s) ^ 3 * partial3 i f (Function.update x i s) := by linarith
      rw [hneg]
      calc -∫ s in x i..s₀,
              4 * f (Function.update x i s) ^ 3 * partial3 i f (Function.update x i s)
          = ∫ s in x i..s₀,
              -(4 * f (Function.update x i s) ^ 3 * partial3 i f (Function.update x i s)) :=
            (intervalIntegral.integral_neg).symm
        _ ≤ ∫ s in x i..s₀,
              4 * (|f (Function.update x i s)| ^ 3 * |partial3 i f (Function.update x i s)|) :=
            intervalIntegral.integral_mono_on hge
              (((hdiff_c.mono fun s hs ↦
                ⟨hx.1.trans hs.1, hs.2.trans hs₀.2⟩).neg).intervalIntegrable_of_Icc
                hge)
              ((continuousOn_const.mul (hdom_c.mono fun s hs ↦
                ⟨hx.1.trans hs.1, hs.2.trans hs₀.2⟩)).intervalIntegrable_of_Icc hge)
              fun s hs ↦ (neg_le_abs _).trans (hbd_fn s ⟨hx.1.trans hs.1, hs.2.trans hs₀.2⟩)
        _ ≤ ∫ s in (0 : ℝ)..L,
              4 * (|f (Function.update x i s)| ^ 3 * |partial3 i f (Function.update x i s)|) := by
            refine intervalIntegral.integral_mono_interval hx.1 hge hs₀.2 ?_
              ((continuousOn_const.mul hdom_c).intervalIntegrable_of_Icc hL.le)
            filter_upwards with s; positivity
        _ = 4 * ∫ s in (0 : ℝ)..L,
              |f (Function.update x i s)| ^ 3 * |partial3 i f (Function.update x i s)| :=
            intervalIntegral.integral_const_mul 4 _
  have hgx : g (x i) = f x ^ 4 := by dsimp [g]; rw [Function.update_eq_self]
  dsimp only [g] at hmin_le
  linarith [hgx, hmin_le, hftc_le]

/-- **Unconditional 3D Sobolev Embedding `H¹(𝕋³) ↪ L⁶(𝕋³)`** (scalar, proved via Loomis–Whitney):
for ANY `L > 0` and ANY `C¹` function `f : Vec3 → ℝ` on `[0, L]³`:
**`‖f‖_{L⁶(𝕋³)} ≤ L⁻¹ ‖f‖_{L²(𝕋³)} + 4 ‖∇f‖_{L²(𝕋³)}`** (see [evans2010], Chapter 5)! -/
@[main_result, cite evans2010 "Chapter 5 (3D Sobolev embedding H^1 -> L^6 via Loomis–Whitney)"]
theorem torus_sobolev_l6_scalar {L : ℝ} (hL : 0 < L) {f : Vec3 → ℝ}
    (hd : ∀ p ∈ torusBox L, DifferentiableAt ℝ f (toVec3 p))
    (hc : ContinuousOn (fun p ↦ f (toVec3 p)) (torusBox L))
    (hcp : ∀ i : Fin 3, ContinuousOn (fun p ↦ partial3 i f (toVec3 p)) (torusBox L)) :
    torusLpNorm L 6 f ≤
      L⁻¹ * torusLpNorm L 2 f +
      4 * Real.sqrt (torusIntegral3 L (fun x ↦
        partial3 0 f x ^ 2 + partial3 1 f x ^ 2 + partial3 2 f x ^ 2)) := by
  set μ : Measure ℝ := volume.restrict (Ioc 0 L)
  have : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let M0 : ℝ × ℝ → ℝ := fun q ↦
    ∫ x0 : ℝ, L⁻¹ * f (toVec3 (x0, q.1, q.2)) ^ 4 +
      4 * (|f (toVec3 (x0, q.1, q.2))| ^ 3 * |partial3 0 f (toVec3 (x0, q.1, q.2))|) ∂μ
  let M1 : ℝ × ℝ → ℝ := fun q ↦
    ∫ x1 : ℝ, L⁻¹ * f (toVec3 (q.1, x1, q.2)) ^ 4 +
      4 * (|f (toVec3 (q.1, x1, q.2))| ^ 3 * |partial3 1 f (toVec3 (q.1, x1, q.2))|) ∂μ
  let M2 : ℝ × ℝ → ℝ := fun q ↦
    ∫ x2 : ℝ, L⁻¹ * f (toVec3 (q.1, q.2, x2)) ^ 4 +
      4 * (|f (toVec3 (q.1, q.2, x2))| ^ 3 * |partial3 2 f (toVec3 (q.1, q.2, x2))|) ∂μ
  let φ : Fin 3 → Vec3 → ℝ := fun i x ↦
    L⁻¹ * f x ^ 4 + 4 * (|f x| ^ 3 * |partial3 i f x|)
  have hφ_c : ∀ i : Fin 3, ContinuousOn (fun p ↦ φ i (toVec3 p)) (torusBox L) := fun i ↦
    (continuousOn_const.mul (hc.pow 4)).add
      (continuousOn_const.mul ((hc.abs.pow 3).mul (hcp i).abs))
  have hφ_nn : ∀ i : Fin 3, ∀ p : Tri3, 0 ≤ φ i (toVec3 p) := fun i p ↦ by
    dsimp [φ]; positivity
  have hM_c : ∀ (i : Fin 3),
      ContinuousOn (match i with | 0 => M0 | 1 => M1 | 2 => M2) (Icc 0 L ×ˢ Icc 0 L) := by
    intro i
    obtain ⟨C, hC⟩ := (isCompact_torusBox L).exists_bound_of_continuousOn (hφ_c i)
    fin_cases i
    · refine continuousOn_of_dominated (bound := fun _ ↦ C) ?_ ?_ (integrable_const C) ?_
      · intro q hq
        exact (((hφ_c 0).comp (continuous_id.prodMk continuous_const).continuousOn
          fun s hs ↦ ⟨hs, hq⟩).integrableOn_compact isCompact_Icc |>.mono_set
          Ioc_subset_Icc_self).aestronglyMeasurable
      · intro q hq; filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact hC (s, q) ⟨Ioc_subset_Icc_self hs, hq⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact (hφ_c 0).comp (continuous_const.prodMk continuous_id).continuousOn
          fun q hq ↦ ⟨Ioc_subset_Icc_self hs, hq⟩
    · refine continuousOn_of_dominated (bound := fun _ ↦ C) ?_ ?_ (integrable_const C) ?_
      · intro q hq
        exact (((hφ_c 1).comp
          (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
          fun s hs ↦ ⟨hq.1, hs, hq.2⟩).integrableOn_compact isCompact_Icc |>.mono_set
          Ioc_subset_Icc_self).aestronglyMeasurable
      · intro q hq; filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact hC (q.1, s, q.2) ⟨hq.1, Ioc_subset_Icc_self hs, hq.2⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact (hφ_c 1).comp
          (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousOn
          fun q hq ↦ ⟨hq.1, Ioc_subset_Icc_self hs, hq.2⟩
    · refine continuousOn_of_dominated (bound := fun _ ↦ C) ?_ ?_ (integrable_const C) ?_
      · intro q hq
        exact (((hφ_c 2).comp
          (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
          fun s hs ↦ ⟨hq.1, hq.2, hs⟩).integrableOn_compact isCompact_Icc |>.mono_set
          Ioc_subset_Icc_self).aestronglyMeasurable
      · intro q hq; filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact hC (q.1, q.2, s) ⟨hq.1, hq.2, Ioc_subset_Icc_self hs⟩
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact (hφ_c 2).comp
          (continuous_fst.prodMk (continuous_snd.prodMk continuous_const)).continuousOn
          fun q hq ↦ ⟨hq.1, hq.2, Ioc_subset_Icc_self hs⟩
  have hM0_nn : ∀ q ∈ Icc 0 L ×ˢ Icc 0 L, 0 ≤ M0 q := fun _ _ ↦
    integral_nonneg fun s ↦ hφ_nn 0 (s, _)
  have hM1_nn : ∀ q ∈ Icc 0 L ×ˢ Icc 0 L, 0 ≤ M1 q := fun _ _ ↦
    integral_nonneg fun s ↦ hφ_nn 1 (_, s, _)
  have hM2_nn : ∀ q ∈ Icc 0 L ×ˢ Icc 0 L, 0 ≤ M2 q := fun _ _ ↦
    integral_nonneg fun s ↦ hφ_nn 2 (_, _, s)
  have hpt : ∀ p ∈ torusBox L,
      |f (toVec3 p)| ^ 6 ≤
        Real.sqrt (M0 (p.2.1, p.2.2)) * Real.sqrt (M1 (p.1, p.2.2)) *
        Real.sqrt (M2 (p.1, p.2.1)) := fun p hp ↦ by
    have hb0 : f (toVec3 p) ^ 4 ≤ M0 (p.2.1, p.2.2) := by
      have h := pow4_le_line_bound hL (i := 0) (f := f) (x := toVec3 p) hp.1
        (fun s hs ↦ by
          have heq : Function.update (toVec3 p) 0 s = toVec3 (s, p.2.1, p.2.2) := by
            ext j; fin_cases j <;> simp [toVec3]
          rw [heq]; exact hd (s, p.2.1, p.2.2) ⟨hs, hp.2⟩)
        (by
          refine (hc.comp (continuous_id.prodMk continuous_const).continuousOn
            fun s hs ↦ ⟨hs, hp.2⟩).congr fun s _ ↦ ?_
          congr 1; ext j; fin_cases j <;> simp [toVec3])
        (by
          refine ((hcp 0).comp (continuous_id.prodMk continuous_const).continuousOn
            fun s hs ↦ ⟨hs, hp.2⟩).congr fun s _ ↦ ?_
          congr 1; ext j; fin_cases j <;> simp [toVec3])
      have hM0_eq : M0 (p.2.1, p.2.2) =
          L⁻¹ * (∫ s in (0 : ℝ)..L, f (Function.update (toVec3 p) 0 s) ^ 4) +
            4 * ∫ s in (0 : ℝ)..L, |f (Function.update (toVec3 p) 0 s)| ^ 3 *
              |partial3 0 f (Function.update (toVec3 p) 0 s)| := by
        have hi1 : Integrable (fun x0 : ℝ ↦ L⁻¹ * f (toVec3 (x0, p.2.1, p.2.2)) ^ 4) μ :=
          (((hc.comp (continuous_id.prodMk continuous_const).continuousOn
              fun s hs ↦ ⟨hs, hp.2⟩).pow 4).const_mul L⁻¹).integrableOn_compact isCompact_Icc
            |>.mono_set Ioc_subset_Icc_self
        have hi2 : Integrable (fun x0 : ℝ ↦
            4 * (|f (toVec3 (x0, p.2.1, p.2.2))| ^ 3 *
              |partial3 0 f (toVec3 (x0, p.2.1, p.2.2))|)) μ :=
          ((((hc.comp (continuous_id.prodMk continuous_const).continuousOn
              fun s hs ↦ ⟨hs, hp.2⟩).abs.pow 3).mul
            ((hcp 0).comp (continuous_id.prodMk continuous_const).continuousOn
              fun s hs ↦ ⟨hs, hp.2⟩).abs).const_mul 4).integrableOn_compact isCompact_Icc
            |>.mono_set Ioc_subset_Icc_self
        dsimp only [M0]
        rw [integral_add hi1 hi2,
          integral_const_mul, integral_const_mul,
          intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le]
        refine congrArg₂ (· + ·) (congrArg (L⁻¹ * ·) ?_) (congrArg (4 * ·) ?_)
        · exact integral_congr_ae (Eventually.of_forall fun s ↦
            congrArg (fun z ↦ f z ^ 4) (by ext j; fin_cases j <;> simp [toVec3]))
        · exact integral_congr_ae (Eventually.of_forall fun s ↦
            congrArg (fun z ↦ |f z| ^ 3 * |partial3 0 f z|)
              (by ext j; fin_cases j <;> simp [toVec3]))
      linarith
    have hb1 : f (toVec3 p) ^ 4 ≤ M1 (p.1, p.2.2) := by
      have h := pow4_le_line_bound hL (i := 1) (f := f) (x := toVec3 p) hp.2.1
        (fun s hs ↦ by
          have heq : Function.update (toVec3 p) 1 s = toVec3 (p.1, s, p.2.2) := by
            ext j; fin_cases j <;> simp [toVec3]
          rw [heq]; exact hd (p.1, s, p.2.2) ⟨hp.1, hs, hp.2.2⟩)
        (by
          refine (hc.comp
            (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
            fun s hs ↦ ⟨hp.1, hs, hp.2.2⟩).congr fun s _ ↦ ?_
          congr 1; ext j; fin_cases j <;> simp [toVec3])
        (by
          refine ((hcp 1).comp
            (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
            fun s hs ↦ ⟨hp.1, hs, hp.2.2⟩).congr fun s _ ↦ ?_
          congr 1; ext j; fin_cases j <;> simp [toVec3])
      have hM1_eq : M1 (p.1, p.2.2) =
          L⁻¹ * (∫ s in (0 : ℝ)..L, f (Function.update (toVec3 p) 1 s) ^ 4) +
            4 * ∫ s in (0 : ℝ)..L, |f (Function.update (toVec3 p) 1 s)| ^ 3 *
              |partial3 1 f (Function.update (toVec3 p) 1 s)| := by
        have hi1 : Integrable (fun x1 : ℝ ↦ L⁻¹ * f (toVec3 (p.1, x1, p.2.2)) ^ 4) μ :=
          (((hc.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
              fun s hs ↦ ⟨hp.1, hs, hp.2.2⟩).pow 4).const_mul L⁻¹).integrableOn_compact
            isCompact_Icc |>.mono_set Ioc_subset_Icc_self
        have hi2 : Integrable (fun x1 : ℝ ↦
            4 * (|f (toVec3 (p.1, x1, p.2.2))| ^ 3 *
              |partial3 1 f (toVec3 (p.1, x1, p.2.2))|)) μ :=
          ((((hc.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
              fun s hs ↦ ⟨hp.1, hs, hp.2.2⟩).abs.pow 3).mul
            ((hcp 1).comp
              (continuous_const.prodMk (continuous_id.prodMk continuous_const)).continuousOn
              fun s hs ↦ ⟨hp.1, hs, hp.2.2⟩).abs).const_mul 4).integrableOn_compact
            isCompact_Icc |>.mono_set Ioc_subset_Icc_self
        dsimp only [M1]
        rw [integral_add hi1 hi2,
          integral_const_mul, integral_const_mul,
          intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le]
        refine congrArg₂ (· + ·) (congrArg (L⁻¹ * ·) ?_) (congrArg (4 * ·) ?_)
        · exact integral_congr_ae (Eventually.of_forall fun s ↦
            congrArg (fun z ↦ f z ^ 4) (by ext j; fin_cases j <;> simp [toVec3]))
        · exact integral_congr_ae (Eventually.of_forall fun s ↦
            congrArg (fun z ↦ |f z| ^ 3 * |partial3 1 f z|)
              (by ext j; fin_cases j <;> simp [toVec3]))
      linarith
    have hb2 : f (toVec3 p) ^ 4 ≤ M2 (p.1, p.2.1) := by
      have h := pow4_le_line_bound hL (i := 2) (f := f) (x := toVec3 p) hp.2.2
        (fun s hs ↦ by
          have heq : Function.update (toVec3 p) 2 s = toVec3 (p.1, p.2.1, s) := by
            ext j; fin_cases j <;> simp [toVec3]
          rw [heq]; exact hd (p.1, p.2.1, s) ⟨hp.1, hp.2.1, hs⟩)
        (by
          refine (hc.comp
            (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
            fun s hs ↦ ⟨hp.1, hp.2.1, hs⟩).congr fun s _ ↦ ?_
          congr 1; ext j; fin_cases j <;> simp [toVec3])
        (by
          refine ((hcp 2).comp
            (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
            fun s hs ↦ ⟨hp.1, hp.2.1, hs⟩).congr fun s _ ↦ ?_
          congr 1; ext j; fin_cases j <;> simp [toVec3])
      have hM2_eq : M2 (p.1, p.2.1) =
          L⁻¹ * (∫ s in (0 : ℝ)..L, f (Function.update (toVec3 p) 2 s) ^ 4) +
            4 * ∫ s in (0 : ℝ)..L, |f (Function.update (toVec3 p) 2 s)| ^ 3 *
              |partial3 2 f (Function.update (toVec3 p) 2 s)| := by
        have hi1 : Integrable (fun x2 : ℝ ↦ L⁻¹ * f (toVec3 (p.1, p.2.1, x2)) ^ 4) μ :=
          (((hc.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
              fun s hs ↦ ⟨hp.1, hp.2.1, hs⟩).pow 4).const_mul L⁻¹).integrableOn_compact
            isCompact_Icc |>.mono_set Ioc_subset_Icc_self
        have hi2 : Integrable (fun x2 : ℝ ↦
            4 * (|f (toVec3 (p.1, p.2.1, x2))| ^ 3 *
              |partial3 2 f (toVec3 (p.1, p.2.1, x2))|)) μ :=
          ((((hc.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
              fun s hs ↦ ⟨hp.1, hp.2.1, hs⟩).abs.pow 3).mul
            ((hcp 2).comp
              (continuous_const.prodMk (continuous_const.prodMk continuous_id)).continuousOn
              fun s hs ↦ ⟨hp.1, hp.2.1, hs⟩).abs).const_mul 4).integrableOn_compact
            isCompact_Icc |>.mono_set Ioc_subset_Icc_self
        dsimp only [M2]
        rw [integral_add hi1 hi2,
          integral_const_mul, integral_const_mul,
          intervalIntegral.integral_of_le hL.le, intervalIntegral.integral_of_le hL.le]
        refine congrArg₂ (· + ·) (congrArg (L⁻¹ * ·) ?_) (congrArg (4 * ·) ?_)
        · exact integral_congr_ae (Eventually.of_forall fun s ↦
            congrArg (fun z ↦ f z ^ 4) (by ext j; fin_cases j <;> simp [toVec3]))
        · exact integral_congr_ae (Eventually.of_forall fun s ↦
            congrArg (fun z ↦ |f z| ^ 3 * |partial3 2 f z|)
              (by ext j; fin_cases j <;> simp [toVec3]))
      linarith
    have hsq0 : f (toVec3 p) ^ 2 ≤ Real.sqrt (M0 (p.2.1, p.2.2)) :=
      (Real.le_sqrt (sq_nonneg _) (hM0_nn _ hp.2)).mpr (by linarith [hb0])
    have hsq1 : f (toVec3 p) ^ 2 ≤ Real.sqrt (M1 (p.1, p.2.2)) :=
      Real.le_sqrt_of_sq_le (by
        calc (f (toVec3 p) ^ 2) ^ 2 = f (toVec3 p) ^ 4 := by ring
          _ ≤ M1 (p.1, p.2.2) := hb1)
    have hsq2 : f (toVec3 p) ^ 2 ≤ Real.sqrt (M2 (p.1, p.2.1)) :=
      (Real.le_sqrt (sq_nonneg _) (hM2_nn _ ⟨hp.1, hp.2.1⟩)).mpr (by linarith [hb2])
    have habs6 : |f (toVec3 p)| ^ 6 = f (toVec3 p) ^ 2 * f (toVec3 p) ^ 2 * f (toVec3 p) ^ 2 := by
      rw [show (6 : ℕ) = 2 + 2 + 2 by norm_num, pow_add, pow_add, sq_abs]
    rw [habs6]
    exact mul_le_mul (mul_le_mul hsq0 hsq1 (sq_nonneg _) (Real.sqrt_nonneg _))
      hsq2 (sq_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  -- Integrate the Loomis–Whitney product
  have hlw := loomis_whitney_3d hL.le (hM_c 0) (hM_c 1) (hM_c 2) hM0_nn hM1_nn hM2_nn
  have hc_rhs_lw : ContinuousOn (fun p : Tri3 ↦ Real.sqrt (M0 (p.2.1, p.2.2)) *
      Real.sqrt (M1 (p.1, p.2.2)) * Real.sqrt (M2 (p.1, p.2.1))) (torusBox L) :=
    ((Real.continuous_sqrt.comp_continuousOn
        ((hM_c 0).comp continuous_snd.continuousOn fun p hp ↦ hp.2)).mul
      (Real.continuous_sqrt.comp_continuousOn
        ((hM_c 1).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
          fun p hp ↦ ⟨hp.1, hp.2.2⟩))).mul
      (Real.continuous_sqrt.comp_continuousOn
        ((hM_c 2).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
          fun p hp ↦ ⟨hp.1, hp.2.1⟩))
  have hint_l6 : torusIntegral3 L (fun x ↦ |f x| ^ 6) ≤
      Real.sqrt (∫ q, M0 q ∂μ.prod μ) * Real.sqrt (∫ q, M1 q ∂μ.prod μ) *
      Real.sqrt (∫ q, M2 q ∂μ.prod μ) := by
    refine (integral_mono_ae (integrable_torusMeas_of_continuousOn (f := fun x ↦ |f x| ^ 6)
      (hc.abs.pow 6))
      (by
        rw [torusMeas_eq_restrict]
        exact (hc_rhs_lw.integrableOn_compact (isCompact_torusBox L)).mono_set
          (Set.prod_mono Ioc_subset_Icc_self
            (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))) ?_).trans hlw
    filter_upwards [ae_mem_torusBox L] with p hp
    exact hpt p hp
  -- Identify the three double integrals with `torusIntegral3 L (φ i)`
  have hI0 : ∫ q, M0 q ∂μ.prod μ = torusIntegral3 L (φ 0) := by
    unfold torusIntegral3
    have hi := integrable_torusMeas_of_continuousOn (hφ_c 0)
    change _ = ∫ p : Tri3, φ 0 (toVec3 p) ∂μ.prod (μ.prod μ)
    exact (integral_prod_symm (fun p : Tri3 ↦ φ 0 (toVec3 p)) hi).symm
  have hI1 : ∫ q, M1 q ∂μ.prod μ = torusIntegral3 L (φ 1) := by
    unfold torusIntegral3
    have hi := integrable_torusMeas_of_continuousOn (hφ_c 1)
    change _ = ∫ p : Tri3, φ 1 (toVec3 p) ∂μ.prod (μ.prod μ)
    rw [integral_prod _ hi, integral_prod _ (by
      rw [Measure.prod_restrict]
      exact ((hM_c 1).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))]
    refine integral_congr_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
      have hi_bc : Integrable (fun q : ℝ × ℝ ↦ φ 1 (toVec3 (a, q))) (μ.prod μ) := by
        rw [Measure.prod_restrict]
        exact (((hφ_c 1).comp (continuous_const.prodMk continuous_id).continuousOn
          fun q hq ↦ ⟨Ioc_subset_Icc_self ha, hq⟩).integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      exact (integral_prod_symm (fun q : ℝ × ℝ ↦ φ 1 (toVec3 (a, q))) hi_bc).symm)
  have hI2 : ∫ q, M2 q ∂μ.prod μ = torusIntegral3 L (φ 2) := by
    unfold torusIntegral3
    have hi := integrable_torusMeas_of_continuousOn (hφ_c 2)
    change _ = ∫ p : Tri3, φ 2 (toVec3 p) ∂μ.prod (μ.prod μ)
    rw [integral_prod _ hi, integral_prod _ (by
      rw [Measure.prod_restrict]
      exact ((hM_c 2).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))]
    refine integral_congr_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
      have hi_bc : Integrable (fun q : ℝ × ℝ ↦ φ 2 (toVec3 (a, q))) (μ.prod μ) := by
        rw [Measure.prod_restrict]
        exact (((hφ_c 2).comp (continuous_const.prodMk continuous_id).continuousOn
          fun q hq ↦ ⟨Ioc_subset_Icc_self ha, hq⟩).integrableOn_compact
          (isCompact_Icc.prod isCompact_Icc)).mono_set
          (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
      rw [integral_prod _ hi_bc])
  -- Bound each `torusIntegral3 L (φ i)` using Cauchy–Schwarz
  set n2 : ℝ := torusLpNorm L 2 f
  set n6 : ℝ := torusLpNorm L 6 f
  set ng : ℝ := Real.sqrt (torusIntegral3 L (fun x ↦
    partial3 0 f x ^ 2 + partial3 1 f x ^ 2 + partial3 2 f x ^ 2))
  have hI6_nn : 0 ≤ torusIntegral3 L (fun x ↦ |f x| ^ 6) :=
    torusIntegral3_nonneg fun _ _ ↦ by positivity
  have hI2_nn : 0 ≤ torusIntegral3 L (fun x ↦ |f x| ^ 2) :=
    torusIntegral3_nonneg fun _ _ ↦ by positivity
  have hn6_nn : 0 ≤ n6 := by
    dsimp [n6, torusLpNorm]
    exact Real.rpow_nonneg (torusIntegral3_nonneg fun _ _ ↦ by positivity) _
  have hcs_f4 : torusIntegral3 L (fun x ↦ f x ^ 4) ≤ n2 * n6 ^ 3 := by
    have hcs := torusIntegral3_cs (f := fun x ↦ |f x|) (g := fun x ↦ |f x| ^ 3)
      hc.abs (hc.abs.pow 3) (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ by positivity)
    have h1 : (fun x : Vec3 ↦ |f x| * |f x| ^ 3) = fun x ↦ f x ^ 4 := funext fun x ↦ by
      rw [show |f x| * |f x| ^ 3 = |f x| ^ 4 by ring, show (4 : ℕ) = 2 * 2 by norm_num,
        pow_mul, sq_abs, ← pow_mul]
    have h2 : (fun x : Vec3 ↦ (|f x| ^ 3) ^ 2) = fun x ↦ |f x| ^ 6 := funext fun x ↦ by ring
    rw [h1, h2] at hcs
    have hsq2 : Real.sqrt (torusIntegral3 L (fun x ↦ |f x| ^ 2)) = n2 := by
      dsimp [n2, torusLpNorm]; rw [Real.sqrt_eq_rpow]
      congr 1; refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_); norm_cast
    have hsq6 : Real.sqrt (torusIntegral3 L (fun x ↦ |f x| ^ 6)) = n6 ^ 3 := by
      have h6eq : torusIntegral3 L (fun x ↦ |f x| ^ (6 : ℝ)) =
          torusIntegral3 L (fun x ↦ |f x| ^ 6) :=
        integral_congr_ae (Eventually.of_forall fun p ↦ by norm_cast)
      dsimp [n6, torusLpNorm]
      rw [h6eq, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hI6_nn]
      norm_num
    rw [hsq2, hsq6] at hcs
    exact hcs
  have hφ_bd : ∀ i : Fin 3, torusIntegral3 L (φ i) ≤ n6 ^ 3 * (L⁻¹ * n2 + 4 * ng) := fun i ↦ by
    have hcs := torusIntegral3_cs (f := fun x ↦ |f x| ^ 3) (g := fun x ↦ |partial3 i f x|)
      (hc.abs.pow 3) (hcp i).abs (fun _ _ ↦ by positivity) (fun _ _ ↦ abs_nonneg _)
    have h2 : (fun x : Vec3 ↦ (|f x| ^ 3) ^ 2) = fun x ↦ |f x| ^ 6 := funext fun x ↦ by ring
    have h3 : (fun x : Vec3 ↦ |partial3 i f x| ^ 2) = fun x ↦ partial3 i f x ^ 2 :=
      funext fun x ↦ sq_abs _
    rw [h2, h3] at hcs
    have hsq6 : Real.sqrt (torusIntegral3 L (fun x ↦ |f x| ^ 6)) = n6 ^ 3 := by
      have h6eq : torusIntegral3 L (fun x ↦ |f x| ^ (6 : ℝ)) =
          torusIntegral3 L (fun x ↦ |f x| ^ 6) :=
        integral_congr_ae (Eventually.of_forall fun p ↦ by norm_cast)
      dsimp [n6, torusLpNorm]
      rw [h6eq, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hI6_nn]
      norm_num
    have hdp_le : Real.sqrt (torusIntegral3 L (fun x ↦ partial3 i f x ^ 2)) ≤ ng := by
      refine Real.sqrt_le_sqrt (torusIntegral3_mono ((hcp i).pow 2)
        (((hcp 0).pow 2).add ((hcp 1).pow 2) |>.add ((hcp 2).pow 2)) fun p _ ↦ ?_)
      fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        nlinarith [sq_nonneg (partial3 0 f (toVec3 p)), sq_nonneg (partial3 1 f (toVec3 p)),
          sq_nonneg (partial3 2 f (toVec3 p))]
    rw [hsq6] at hcs
    have hcs' : torusIntegral3 L (fun x ↦ |f x| ^ 3 * |partial3 i f x|) ≤ n6 ^ 3 * ng :=
      hcs.trans (mul_le_mul_of_nonneg_left hdp_le (pow_nonneg hn6_nn 3))
    have hsplit : torusIntegral3 L (φ i) =
        L⁻¹ * torusIntegral3 L (fun x ↦ f x ^ 4) +
        4 * torusIntegral3 L (fun x ↦ |f x| ^ 3 * |partial3 i f x|) := by
      dsimp [φ]
      rw [torusIntegral3_add ((hc.pow 4).const_mul L⁻¹)
        (((hc.abs.pow 3).mul (hcp i).abs).const_mul 4),
        torusIntegral3_const_mul, torusIntegral3_const_mul]
    rw [hsplit]
    have h1 := mul_le_mul_of_nonneg_left hcs_f4 (inv_nonneg.mpr hL.le)
    linarith
  have hB_nn : 0 ≤ L⁻¹ * n2 + 4 * ng :=
    add_nonneg (mul_nonneg (inv_nonneg.mpr hL.le)
      (Real.rpow_nonneg (torusIntegral3_nonneg fun _ _ ↦ by positivity) (1 / 2 : ℝ)))
      (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  rw [hI0, hI1, hI2] at hint_l6
  have hn6_pow6 : n6 ^ 6 = torusIntegral3 L (fun x ↦ |f x| ^ 6) := by
    have h6eq : torusIntegral3 L (fun x ↦ |f x| ^ (6 : ℝ)) =
        torusIntegral3 L (fun x ↦ |f x| ^ 6) :=
      integral_congr_ae (Eventually.of_forall fun p ↦ by norm_cast)
    dsimp [n6, torusLpNorm]; rw [h6eq]
    calc ((torusIntegral3 L fun x ↦ |f x| ^ 6) ^ (1 / 6 : ℝ)) ^ 6
        = ((torusIntegral3 L fun x ↦ |f x| ^ 6) ^ (1 / 6 : ℝ)) ^ ((6 : ℕ) : ℝ) :=
          (Real.rpow_natCast _ 6).symm
      _ = (torusIntegral3 L fun x ↦ |f x| ^ 6) ^ ((1 / 6 : ℝ) * 6) := by
          rw [← Real.rpow_mul hI6_nn]; norm_num
      _ = torusIntegral3 L fun x ↦ |f x| ^ 6 := by norm_num
  have hprod : n6 ^ 6 ≤ (n6 ^ 3 * (L⁻¹ * n2 + 4 * ng)) * Real.sqrt (n6 ^ 3 * (L⁻¹ * n2 + 4 * ng)) :=
    by
      have h0 := Real.sqrt_le_sqrt (hφ_bd 0)
      have h1 := Real.sqrt_le_sqrt (hφ_bd 1)
      have h2 := Real.sqrt_le_sqrt (hφ_bd 2)
      rw [hn6_pow6]
      calc torusIntegral3 L (fun x ↦ |f x| ^ 6)
          ≤ Real.sqrt (torusIntegral3 L (φ 0)) * Real.sqrt (torusIntegral3 L (φ 1)) *
              Real.sqrt (torusIntegral3 L (φ 2)) := hint_l6
        _ ≤ Real.sqrt (n6 ^ 3 * (L⁻¹ * n2 + 4 * ng)) *
              Real.sqrt (n6 ^ 3 * (L⁻¹ * n2 + 4 * ng)) *
              Real.sqrt (n6 ^ 3 * (L⁻¹ * n2 + 4 * ng)) :=
            mul_le_mul (mul_le_mul h0 h1 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
              h2 (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        _ = (n6 ^ 3 * (L⁻¹ * n2 + 4 * ng)) * Real.sqrt (n6 ^ 3 * (L⁻¹ * n2 + 4 * ng)) := by
            rw [Real.mul_self_sqrt (mul_nonneg (pow_nonneg hn6_nn 3) hB_nn)]
  by_cases hn6_0 : n6 = 0
  · rw [hn6_0]; exact hB_nn
  · have hn6_pos : 0 < n6 := lt_of_le_of_ne hn6_nn (Ne.symm hn6_0)
    have hsq : n6 ^ 12 ≤ (n6 ^ 3 * (L⁻¹ * n2 + 4 * ng)) ^ 3 := by
      have h1 := pow_le_pow_left₀ (pow_nonneg hn6_nn 6) hprod 2
      rw [← pow_mul, mul_pow, Real.sq_sqrt (mul_nonneg (pow_nonneg hn6_nn 3) hB_nn)] at h1
      linarith [h1, show (6 : ℕ) * 2 = 12 by norm_num,
        show (n6 ^ 3 * (L⁻¹ * n2 + 4 * ng)) ^ 2 * (n6 ^ 3 * (L⁻¹ * n2 + 4 * ng)) =
          (n6 ^ 3 * (L⁻¹ * n2 + 4 * ng)) ^ 3 by ring]
    rw [mul_pow, ← pow_mul] at hsq
    have hcancel : n6 ^ 3 ≤ (L⁻¹ * n2 + 4 * ng) ^ 3 := by
      have hp9 : 0 < n6 ^ 9 := pow_pos hn6_pos 9
      nlinarith [show n6 ^ 12 = n6 ^ 9 * n6 ^ 3 by ring,
        show (3 : ℕ) * 3 = 9 by norm_num]
    exact le_of_pow_le_pow_left₀ (by norm_num : 3 ≠ 0) hB_nn hcancel

/-- **3D Vector Sobolev Embedding `H¹(𝕋³; ℝ³) ↪ L⁶(𝕋³; ℝ³)`**:
`‖ω‖_{L⁶(𝕋³)} ≤ 3 L⁻¹ ‖ω‖_{L²(𝕋³)} + 12 ‖∇ω‖_{L²(𝕋³)}`. -/
theorem torus_sobolev_l6_vec {L : ℝ} (hL : 0 < L) {ω : Vec3 → Vec3}
    (hd : ∀ p ∈ torusBox L, ∀ k : Fin 3, DifferentiableAt ℝ (fun y ↦ ω y k) (toVec3 p))
    (hc : ∀ k : Fin 3, ContinuousOn (fun p ↦ ω (toVec3 p) k) (torusBox L))
    (hcp : ∀ k i : Fin 3,
      ContinuousOn (fun p ↦ partial3 i (fun y ↦ ω y k) (toVec3 p)) (torusBox L)) :
    torusLpNorm L 6 (fun x ↦ Real.sqrt (normSq3 (ω x))) ≤
      3 * L⁻¹ * torusLpNorm L 2 (fun x ↦ Real.sqrt (normSq3 (ω x))) +
      12 * Real.sqrt (torusIntegral3 L (gradNormSq3 ω)) := by
  have hk_bd : ∀ k : Fin 3,
      torusLpNorm L 6 (fun x ↦ ω x k) ≤
        L⁻¹ * torusLpNorm L 2 (fun x ↦ ω x k) +
        4 * Real.sqrt (torusIntegral3 L (fun x ↦
          partial3 0 (fun y ↦ ω y k) x ^ 2 +
          partial3 1 (fun y ↦ ω y k) x ^ 2 +
          partial3 2 (fun y ↦ ω y k) x ^ 2)) :=
    fun k ↦ torus_sobolev_l6_scalar hL (fun p hp ↦ hd p hp k) (hc k) (hcp k)
  have hpt6 : ∀ x : Vec3,
      |Real.sqrt (normSq3 (ω x))| ^ (6 : ℝ) ≤ 9 * (|ω x 0| ^ 6 + |ω x 1| ^ 6 + |ω x 2| ^ 6) :=
    fun x ↦ by
      rw [abs_of_nonneg (Real.sqrt_nonneg _),
        show (6 : ℝ) = ((2 * 3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_mul,
        Real.sq_sqrt (normSq3_nonneg _)]
      have hs0 : |ω x 0| ^ 6 = ω x 0 ^ 6 := by
        rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, sq_abs, ← pow_mul]
      have hs1 : |ω x 1| ^ 6 = ω x 1 ^ 6 := by
        rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, sq_abs, ← pow_mul]
      have hs2 : |ω x 2| ^ 6 = ω x 2 ^ 6 := by
        rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, sq_abs, ← pow_mul]
      rw [hs0, hs1, hs2]; dsimp [normSq3, dot3]
      have h0 := sq_nonneg (ω x 0 ^ 2 - ω x 1 ^ 2)
      have h1 := sq_nonneg (ω x 1 ^ 2 - ω x 2 ^ 2)
      have h2 := sq_nonneg (ω x 2 ^ 2 - ω x 0 ^ 2)
      nlinarith [sq_nonneg (ω x 0), sq_nonneg (ω x 1), sq_nonneg (ω x 2)]
  have hc_n : ContinuousOn (fun p ↦ Real.sqrt (normSq3 (ω (toVec3 p)))) (torusBox L) :=
    Real.continuous_sqrt.comp_continuousOn
      ((((hc 0).mul (hc 0)).add ((hc 1).mul (hc 1))).add ((hc 2).mul (hc 2)))
  have hI6 : torusIntegral3 L (fun x ↦ |Real.sqrt (normSq3 (ω x))| ^ (6 : ℝ)) ≤
      9 * (torusIntegral3 L (fun x ↦ |ω x 0| ^ 6) +
           torusIntegral3 L (fun x ↦ |ω x 1| ^ 6) +
           torusIntegral3 L (fun x ↦ |ω x 2| ^ 6)) := by
    rw [← torusIntegral3_add ((hc 0).abs.pow 6) ((hc 1).abs.pow 6),
        ← torusIntegral3_add (((hc 0).abs.pow 6).add ((hc 1).abs.pow 6)) ((hc 2).abs.pow 6),
        ← torusIntegral3_const_mul]
    exact torusIntegral3_mono (hc_n.abs.rpow_const fun _ _ ↦ Or.inr (by norm_num))
      (continuousOn_const.mul ((((hc 0).abs.pow 6).add ((hc 1).abs.pow 6)).add
        ((hc 2).abs.pow 6))) fun p _ ↦ hpt6 (toVec3 p)
  have hcomp_le : ∀ k : Fin 3,
      torusIntegral3 L (fun x ↦ |ω x k| ^ 6) ≤
        (L⁻¹ * torusLpNorm L 2 (fun x ↦ Real.sqrt (normSq3 (ω x))) +
         4 * Real.sqrt (torusIntegral3 L (gradNormSq3 ω))) ^ 6 := fun k ↦ by
    have h1 : torusLpNorm L 2 (fun x ↦ ω x k) ≤
        torusLpNorm L 2 (fun x ↦ Real.sqrt (normSq3 (ω x))) := by
      dsimp [torusLpNorm]
      refine Real.rpow_le_rpow (torusIntegral3_nonneg fun _ _ ↦ by positivity) ?_ (by norm_num)
      refine torusIntegral3_mono ((hc k).abs.rpow_const fun _ _ ↦ Or.inr (by norm_num))
        (hc_n.abs.rpow_const fun _ _ ↦ Or.inr (by norm_num)) fun p _ ↦ ?_
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast,
        sq_abs, sq_abs, Real.sq_sqrt (normSq3_nonneg _)]
      dsimp [normSq3, dot3]
      fin_cases k <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        nlinarith [mul_self_nonneg (ω (toVec3 p) 0),
          mul_self_nonneg (ω (toVec3 p) 1), mul_self_nonneg (ω (toVec3 p) 2)]
    have h2 : Real.sqrt (torusIntegral3 L (fun x ↦
          partial3 0 (fun y ↦ ω y k) x ^ 2 +
          partial3 1 (fun y ↦ ω y k) x ^ 2 +
          partial3 2 (fun y ↦ ω y k) x ^ 2)) ≤
        Real.sqrt (torusIntegral3 L (gradNormSq3 ω)) := by
      refine Real.sqrt_le_sqrt (torusIntegral3_mono
        ((((hcp k 0).pow 2).add ((hcp k 1).pow 2)).add ((hcp k 2).pow 2))
        (continuousOn_finsetSum _ fun j _ ↦ continuousOn_finsetSum _ fun i _ ↦ (hcp j i).pow 2)
        fun p _ ↦ ?_)
      dsimp [gradNormSq3]; simp only [Fin.sum_univ_three]
      fin_cases k <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        nlinarith [sq_nonneg (partial3 0 (fun y ↦ ω y 0) (toVec3 p)),
        sq_nonneg (partial3 1 (fun y ↦ ω y 0) (toVec3 p)),
        sq_nonneg (partial3 2 (fun y ↦ ω y 0) (toVec3 p)),
        sq_nonneg (partial3 0 (fun y ↦ ω y 1) (toVec3 p)),
        sq_nonneg (partial3 1 (fun y ↦ ω y 1) (toVec3 p)),
        sq_nonneg (partial3 2 (fun y ↦ ω y 1) (toVec3 p)),
        sq_nonneg (partial3 0 (fun y ↦ ω y 2) (toVec3 p)),
        sq_nonneg (partial3 1 (fun y ↦ ω y 2) (toVec3 p)),
        sq_nonneg (partial3 2 (fun y ↦ ω y 2) (toVec3 p))]
    have hbd : torusLpNorm L 6 (fun x ↦ ω x k) ≤
        L⁻¹ * torusLpNorm L 2 (fun x ↦ Real.sqrt (normSq3 (ω x))) +
        4 * Real.sqrt (torusIntegral3 L (gradNormSq3 ω)) :=
      (hk_bd k).trans (add_le_add (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hL.le))
        (mul_le_mul_of_nonneg_left h2 (by norm_num)))
    have hnn_k : 0 ≤ torusIntegral3 L (fun x ↦ |ω x k| ^ 6) :=
      torusIntegral3_nonneg fun _ _ ↦ by positivity
    have heq6 : torusLpNorm L 6 (fun x ↦ ω x k) ^ 6 = torusIntegral3 L (fun x ↦ |ω x k| ^ 6) := by
      dsimp [torusLpNorm]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (torusIntegral3_nonneg fun _ _ ↦ by positivity)]
      norm_num
    rw [← heq6]
    exact pow_le_pow_left₀ (Real.rpow_nonneg (by
      exact torusIntegral3_nonneg fun _ _ ↦ by positivity) _) hbd 6
  set B : ℝ := L⁻¹ * torusLpNorm L 2 (fun x ↦ Real.sqrt (normSq3 (ω x))) +
    4 * Real.sqrt (torusIntegral3 L (gradNormSq3 ω))
  have hB_nn : 0 ≤ B := add_nonneg
    (mul_nonneg (inv_nonneg.mpr hL.le) (Real.rpow_nonneg
      (torusIntegral3_nonneg fun _ _ ↦ by positivity) _))
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  have htot : torusIntegral3 L (fun x ↦ |Real.sqrt (normSq3 (ω x))| ^ (6 : ℝ)) ≤ (3 * B) ^ 6 := by
    calc torusIntegral3 L (fun x ↦ |Real.sqrt (normSq3 (ω x))| ^ (6 : ℝ))
        ≤ 9 * (B ^ 6 + B ^ 6 + B ^ 6) := by
          linarith [hI6, hcomp_le 0, hcomp_le 1, hcomp_le 2]
      _ = 27 * B ^ 6 := by ring
      _ ≤ 729 * B ^ 6 := by nlinarith [pow_nonneg hB_nn 6]
      _ = (3 * B) ^ 6 := by ring
  have hpow := Real.rpow_le_rpow (torusIntegral3_nonneg fun _ _ ↦ by positivity) htot
    (by norm_num : (0 : ℝ) ≤ 1 / 6)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith [hB_nn] : 0 ≤ 3 * B)] at hpow
  norm_num at hpow
  have heq2 : torusIntegral3 L (fun x ↦ |Real.sqrt (normSq3 (ω x))| ^ (2 : ℝ)) =
      torusIntegral3 L (fun x ↦ |Real.sqrt (normSq3 (ω x))| ^ 2) :=
    integral_congr_ae (Eventually.of_forall fun p ↦ by norm_cast)
  have heq6 : torusIntegral3 L (fun x ↦ |Real.sqrt (normSq3 (ω x))| ^ (6 : ℝ)) =
      torusIntegral3 L (fun x ↦ |Real.sqrt (normSq3 (ω x))| ^ 6) :=
    integral_congr_ae (Eventually.of_forall fun p ↦ by norm_cast)
  dsimp [torusLpNorm, B] at hpow ⊢
  calc (torusIntegral3 L fun x ↦ |Real.sqrt (normSq3 (ω x))| ^ (6 : ℝ)) ^ (1 / 6 : ℝ)
      = (torusIntegral3 L fun x ↦ |Real.sqrt (normSq3 (ω x))| ^ 6) ^ (1 / 6 : ℝ) := by
        rw [heq6]
    _ ≤ 3 * B := by
        simpa only [B, torusLpNorm, heq2, show (1 / 6 : ℝ) = 6⁻¹ by norm_num] using hpow
    _ = _ := by dsimp [B, torusLpNorm]; rw [heq2]; ring

/-- **3D Gagliardo–Nirenberg / Hölder interpolation on `𝕋³`**:
for any `q > 3` and `r := 2 q / (q - 2) ∈ (2, 6)`:
`‖f‖_{L^r(𝕋³)} ≤ ‖f‖_{L²(𝕋³)}^{1 - 3/q} * ‖f‖_{L⁶(𝕋³)}^{3/q}`. -/
theorem torus_gagliardo_nirenberg_interp {L q : ℝ} (hq : 3 < q) {f : Vec3 → ℝ}
    (hf : ContinuousOn (fun p ↦ f (toVec3 p)) (torusBox L))
    (hf_nn : ∀ p ∈ torusBox L, 0 ≤ f (toVec3 p)) :
    let r := 2 * q / (q - 2)
    torusLpNorm L r f ≤
      torusLpNorm L 2 f ^ (1 - 3 / q) * torusLpNorm L 6 f ^ (3 / q) := by
  intro r
  have hq0 : 0 < q := by linarith
  have hq2 : 0 < q - 2 := by linarith
  have hq3 : 0 < q - 3 := by linarith
  have hr_pos : 0 < r := div_pos (by linarith) hq2
  have h1θ_pos : 0 < 1 - 3 / q := by rw [sub_pos, div_lt_one hq0]; exact hq
  have hθ_pos : 0 < 3 / q := div_pos (by norm_num) hq0
  let p₁ : ℝ := 2 / (r * (1 - 3 / q))
  let p₂ : ℝ := 6 / (r * (3 / q))
  have hp₁_eq : p₁ = (q - 2) / (q - 3) := by
    dsimp [p₁, r]; field_simp [hq0.ne', hq2.ne', hq3.ne']
  have hp₂_eq : p₂ = q - 2 := by
    dsimp [p₂, r]; field_simp [hq0.ne', hq2.ne']; ring
  have hp₁₂ : p₁.HolderConjugate p₂ := by
    rw [Real.holderConjugate_iff, hp₁_eq, hp₂_eq]
    refine ⟨(one_lt_div hq3).mpr (by linarith), ?_⟩
    field_simp [hq2.ne', hq3.ne']; ring
  have hpt : ∀ p ∈ torusBox L,
      |f (toVec3 p)| ^ r = f (toVec3 p) ^ (r * (1 - 3 / q)) * f (toVec3 p) ^ (r * (3 / q)) :=
    fun p hp ↦ by
      rw [abs_of_nonneg (hf_nn p hp), ← Real.rpow_add_of_nonneg (hf_nn p hp)
        (mul_nonneg hr_pos.le h1θ_pos.le) (mul_nonneg hr_pos.le hθ_pos.le)]
      congr 1; ring
  have hc1 : ContinuousOn (fun p ↦ f (toVec3 p) ^ (r * (1 - 3 / q))) (torusBox L) :=
    hf.rpow_const fun _ _ ↦ Or.inr (mul_nonneg hr_pos.le h1θ_pos.le)
  have hc2 : ContinuousOn (fun p ↦ f (toVec3 p) ^ (r * (3 / q))) (torusBox L) :=
    hf.rpow_const fun _ _ ↦ Or.inr (mul_nonneg hr_pos.le hθ_pos.le)
  have hholder := torusIntegral3_holder (f := fun x ↦ f x ^ (r * (1 - 3 / q)))
    (g := fun x ↦ f x ^ (r * (3 / q))) hp₁₂ hc1 hc2
    (fun p hp ↦ Real.rpow_nonneg (hf_nn p hp) (r * (1 - 3 / q)))
    (fun p hp ↦ Real.rpow_nonneg (hf_nn p hp) (r * (3 / q)))
  have hpow1 : ∀ x : ℝ, 0 ≤ x → (x ^ (r * (1 - 3 / q))) ^ p₁ = |x| ^ (2 : ℝ) := fun x hx ↦ by
    rw [abs_of_nonneg hx, ← Real.rpow_mul hx]
    congr 1; dsimp [p₁]; field_simp [hr_pos.ne', h1θ_pos.ne']
  have hpow2 : ∀ x : ℝ, 0 ≤ x → (x ^ (r * (3 / q))) ^ p₂ = |x| ^ (6 : ℝ) := fun x hx ↦ by
    rw [abs_of_nonneg hx, ← Real.rpow_mul hx]
    congr 1; dsimp [p₂]; field_simp [hr_pos.ne', hθ_pos.ne']
  have hI_eq : torusIntegral3 L (fun x ↦ |f x| ^ r) ≤
      torusIntegral3 L (fun x ↦ |f x| ^ (2 : ℝ)) ^ (1 / p₁) *
      torusIntegral3 L (fun x ↦ |f x| ^ (6 : ℝ)) ^ (1 / p₂) := by
    rw [show torusIntegral3 L (fun x ↦ |f x| ^ r) =
        torusIntegral3 L (fun x ↦ f x ^ (r * (1 - 3 / q)) * f x ^ (r * (3 / q))) by
      refine integral_congr_ae ?_
      filter_upwards [ae_mem_torusBox L] with p hp; exact hpt p hp]
    refine hholder.trans_eq ?_
    congr 2
    · refine integral_congr_ae ?_
      filter_upwards [ae_mem_torusBox L] with p hp; exact hpow1 _ (hf_nn p hp)
    · refine integral_congr_ae ?_
      filter_upwards [ae_mem_torusBox L] with p hp; exact hpow2 _ (hf_nn p hp)
  have hI2_nn : 0 ≤ torusIntegral3 L (fun x ↦ |f x| ^ (2 : ℝ)) :=
    torusIntegral3_nonneg fun _ _ ↦ by positivity
  have hI6_nn : 0 ≤ torusIntegral3 L (fun x ↦ |f x| ^ (6 : ℝ)) :=
    torusIntegral3_nonneg fun _ _ ↦ by positivity
  have hraise := Real.rpow_le_rpow (torusIntegral3_nonneg fun _ _ ↦ by positivity) hI_eq
    (div_pos one_pos hr_pos).le
  rw [Real.mul_rpow (Real.rpow_nonneg hI2_nn _) (Real.rpow_nonneg hI6_nn _),
      ← Real.rpow_mul hI2_nn, ← Real.rpow_mul hI6_nn] at hraise
  have he1 : 1 / p₁ * (1 / r) = 1 / 2 * (1 - 3 / q) := by
    dsimp [p₁]; field_simp [hr_pos.ne', h1θ_pos.ne']
  have he2 : 1 / p₂ * (1 / r) = 1 / 6 * (3 / q) := by
    dsimp [p₂]; field_simp [hr_pos.ne', hθ_pos.ne']
  rw [he1, he2, Real.rpow_mul hI2_nn, Real.rpow_mul hI6_nn] at hraise
  exact hraise

/-- **Unconditional 3D Beale–Kato–Majda Enstrophy Bound on `𝕋³`** (valid for ALL `ν ≥ 0`,
including 3D Euler `ν = 0` and 3D Navier–Stokes `ν > 0`):
derived directly from the 3D incompressible enstrophy PDE identity, Cauchy–Schwarz, and the
exact periodic identity `‖∇u‖₂ = ‖ω‖₂` — with **zero** assumed `hineq` or `hgron` hypotheses:
**`enstrophy3 L (u t) ≤ enstrophy3 L (u 0) * exp(2 * ∫₀ᵗ W(s) ds)`**
for any continuous upper bound `W(s) ≥ ‖ω(s, x)‖` on `[0, T] × [0, L]³`!
(Note: Beale–Kato–Majda 1984 is not yet in `docs/references.bib`; see [temam1997], Chapter II.) -/
@[main_result, cite temam1997 "Chapter II (BKM L^∞-vorticity enstrophy continuation criterion)"]
theorem bkm_enstrophy_bound_torus {L ν T δ : ℝ} (hL : 0 < L) (hν : 0 ≤ ν) (_hT : 0 ≤ T)
    (hδ : 0 < δ) {u : ℝ → Vec3 → Vec3} {W : ℝ → ℝ}
    (hW_cont : ContinuousOn W (Icc 0 T))
    (hW_bd : ∀ s ∈ Icc 0 T, ∀ p ∈ torusBox L,
      Real.sqrt (normSq3 (curl3 (u s) (toVec3 p))) ≤ W s)
    (hu_c2 : ∀ s ∈ Icc 0 T, ∀ p ∈ torusBox L, ∀ k : Fin 3,
      ContDiffAt ℝ 2 (fun y ↦ u s y k) (toVec3 p))
    (hu_cont : ∀ k : Fin 3, ContinuousOn (fun q : ℝ × Tri3 ↦ u q.1 (toVec3 q.2) k)
      (Icc (-δ) (T + δ) ×ˢ torusBox L))
    (hω_cont : ∀ k : Fin 3, ContinuousOn (fun q : ℝ × Tri3 ↦ curl3 (u q.1) (toVec3 q.2) k)
      (Icc (-δ) (T + δ) ×ˢ torusBox L))
    (hωt_cont : ∀ k : Fin 3, ContinuousOn
      (fun q : ℝ × Tri3 ↦
        -convect3 (u q.1 (toVec3 q.2)) (curl3 (u q.1)) (toVec3 q.2) k +
        convect3 (curl3 (u q.1) (toVec3 q.2)) (u q.1) (toVec3 q.2) k +
        ν * laplacian3 (curl3 (u q.1)) (toVec3 q.2) k)
      (Icc (-δ) (T + δ) ×ˢ torusBox L))
    (hdω : ∀ s ∈ Icc 0 T, ∀ p ∈ torusBox L, ∀ k : Fin 3,
      DifferentiableAt ℝ (fun y ↦ curl3 (u s) y k) (toVec3 p))
    (hdω2 : ∀ s ∈ Icc 0 T, ∀ p ∈ torusBox L, ∀ k i : Fin 3,
      DifferentiableAt ℝ (partial3 i (fun y ↦ curl3 (u s) y k)) (toVec3 p))
    (hc_grad_u : ∀ s ∈ Icc 0 T, ∀ k i : Fin 3,
      ContinuousOn (fun p ↦ partial3 i (fun y ↦ u s y k) (toVec3 p)) (torusBox L))
    (hc_conv_d : ∀ s ∈ Icc 0 T, ∀ i : Fin 3,
      ContinuousOn (fun p ↦ partial3 i (fun y ↦ convect3 (u s y) (u s) y i) (toVec3 p))
        (torusBox L))
    (hc_grad_ω : ∀ s ∈ Icc 0 T, ∀ k i : Fin 3,
      ContinuousOn (fun p ↦ partial3 i (fun y ↦ curl3 (u s) y k) (toVec3 p)) (torusBox L))
    (hc_lap_ω : ∀ s ∈ Icc 0 T, ∀ k i : Fin 3,
      ContinuousOn (fun p ↦ partial3 i (partial3 i (fun y ↦ curl3 (u s) y k)) (toVec3 p))
        (torusBox L))
    (hper_u : ∀ s ∈ Icc 0 T, IsPeriodicVec3 L (u s))
    (hper_du : ∀ s ∈ Icc 0 T, ∀ k i : Fin 3, IsPeriodic3 L (partial3 i (fun y ↦ u s y k)))
    (hper_ω : ∀ s ∈ Icc 0 T, IsPeriodicVec3 L (curl3 (u s)))
    (hper_dω : ∀ s ∈ Icc 0 T, ∀ k i : Fin 3,
      IsPeriodic3 L (partial3 i (fun y ↦ curl3 (u s) y k)))
    (hdiv_u : ∀ s ∈ Icc 0 T, ∀ p ∈ torusBox L, div3 (u s) (toVec3 p) = 0)
    (hdiv_d : ∀ s ∈ Icc 0 T, ∀ p ∈ torusBox L, DifferentiableAt ℝ (div3 (u s)) (toVec3 p))
    (hdiv_p : ∀ s ∈ Icc 0 T, ∀ p ∈ torusBox L, ∀ k : Fin 3,
      partial3 k (div3 (u s)) (toVec3 p) = 0)
    (hvort_pde : ∀ p ∈ torusBox L, ∀ s ∈ Icc (-δ) (T + δ), ∀ k : Fin 3,
      HasDerivAt (fun r ↦ curl3 (u r) (toVec3 p) k)
        (-convect3 (u s (toVec3 p)) (curl3 (u s)) (toVec3 p) k +
          convect3 (curl3 (u s) (toVec3 p)) (u s) (toVec3 p) k +
          ν * laplacian3 (curl3 (u s)) (toVec3 p) k) s) :
    ∀ t ∈ Icc 0 T,
      enstrophy3 L (u t) ≤ enstrophy3 L (u 0) * Real.exp (2 * ∫ s in (0 : ℝ)..t, W s) := by
  let E : ℝ → ℝ := fun s ↦ enstrophy3 L (u s)
  let E' : ℝ → ℝ := fun s ↦
    torusIntegral3 L (fun x ↦ dot3 (convect3 (curl3 (u s) x) (u s) x) (curl3 (u s) x)) -
    ν * higherDissipation3 L (u s)
  have hEd : ∀ s ∈ Icc 0 T, HasDerivAt E (E' s) s := fun s hs ↦ by
    have hsub : Icc (s - δ) (s + δ) ⊆ Icc (-δ) (T + δ) :=
      Icc_subset_Icc (by linarith [hs.1]) (by linarith [hs.2])
    exact ns3d_enstrophy_identity_torus hL.le hδ
      (fun k ↦ (hu_cont k).mono (Set.prod_mono hsub Subset.rfl))
      (fun k ↦ (hω_cont k).mono (Set.prod_mono hsub Subset.rfl))
      (fun k ↦ (hωt_cont k).mono (Set.prod_mono hsub Subset.rfl))
      (fun p hp k ↦ (hu_c2 s hs p hp k).differentiableAt (by norm_num))
      (hdω s hs) (hdω2 s hs) (hc_grad_u s hs) (hc_grad_ω s hs) (hc_lap_ω s hs)
      (hper_u s hs) (hper_ω s hs) (hper_dω s hs) (hdiv_u s hs)
      (fun p hp r hr k ↦ hvort_pde p hp r (hsub hr) k)
  have hineq : ∀ s ∈ Icc 0 T, E' s ≤ 2 * W s * E s := fun s hs ↦ by
    have hhd_nn : 0 ≤ higherDissipation3 L (u s) :=
      torusIntegral3_nonneg fun p _ ↦
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hc_u_s : ∀ k : Fin 3, ContinuousOn (fun p ↦ u s (toVec3 p) k) (torusBox L) := fun k ↦
      (hu_cont k).comp (continuous_const.prodMk continuous_id).continuousOn
        fun p hp ↦ ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, hp⟩
    have hc_ω_s : ∀ k : Fin 3, ContinuousOn (fun p ↦ curl3 (u s) (toVec3 p) k) (torusBox L) :=
      fun k ↦ (hω_cont k).comp (continuous_const.prodMk continuous_id).continuousOn
        fun p hp ↦ ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, hp⟩
    have hc_grad_norm : ContinuousOn (fun p ↦ Real.sqrt (gradNormSq3 (u s) (toVec3 p)))
        (torusBox L) :=
      Real.continuous_sqrt.comp_continuousOn
        (continuousOn_finsetSum _ fun k _ ↦ continuousOn_finsetSum _ fun i _ ↦
          (hc_grad_u s hs k i).pow 2)
    have hc_ω_norm : ContinuousOn (fun p ↦ Real.sqrt (normSq3 (curl3 (u s) (toVec3 p))))
        (torusBox L) :=
      Real.continuous_sqrt.comp_continuousOn
        ((((hc_ω_s 0).mul (hc_ω_s 0)).add ((hc_ω_s 1).mul (hc_ω_s 1))).add
          ((hc_ω_s 2).mul (hc_ω_s 2)))
    have hc_str : ContinuousOn (fun p ↦
        dot3 (convect3 (curl3 (u s) (toVec3 p)) (u s) (toVec3 p)) (curl3 (u s) (toVec3 p)))
        (torusBox L) := by
      unfold dot3 convect3
      exact (((((hc_ω_s 0).mul (hc_grad_u s hs 0 0)).add ((hc_ω_s 1).mul (hc_grad_u s hs 0 1))).add
        ((hc_ω_s 2).mul (hc_grad_u s hs 0 2))).mul (hc_ω_s 0)).add
        (((((hc_ω_s 0).mul (hc_grad_u s hs 1 0)).add ((hc_ω_s 1).mul (hc_grad_u s hs 1 1))).add
          ((hc_ω_s 2).mul (hc_grad_u s hs 1 2))).mul (hc_ω_s 1)) |>.add
        (((((hc_ω_s 0).mul (hc_grad_u s hs 2 0)).add ((hc_ω_s 1).mul (hc_grad_u s hs 2 1))).add
          ((hc_ω_s 2).mul (hc_grad_u s hs 2 2))).mul (hc_ω_s 2))
    have hW_nn : 0 ≤ W s :=
      (Real.sqrt_nonneg _).trans (hW_bd s hs (0, 0, 0) ⟨⟨le_rfl, hL.le⟩, ⟨le_rfl, hL.le⟩,
        ⟨le_rfl, hL.le⟩⟩)
    have hpt_bd : ∀ p ∈ torusBox L,
        dot3 (convect3 (curl3 (u s) (toVec3 p)) (u s) (toVec3 p)) (curl3 (u s) (toVec3 p)) ≤
          W s * (Real.sqrt (gradNormSq3 (u s) (toVec3 p)) *
            Real.sqrt (normSq3 (curl3 (u s) (toVec3 p)))) := fun p hp ↦ by
      have hcs := enstrophy_stretching_cauchy_schwarz
        (fun k j ↦ partial3 j (fun y ↦ u s y k) (toVec3 p)) (curl3 (u s) (toVec3 p))
      have hfrob : ∑ k : Fin 3, ∑ j : Fin 3, partial3 j (fun y ↦ u s y k) (toVec3 p) ^ 2 =
          gradNormSq3 (u s) (toVec3 p) := rfl
      rw [show (fun k : Fin 3 ↦
            curl3 (u s) (toVec3 p) 0 * partial3 0 (fun y ↦ u s y k) (toVec3 p) +
            curl3 (u s) (toVec3 p) 1 * partial3 1 (fun y ↦ u s y k) (toVec3 p) +
            curl3 (u s) (toVec3 p) 2 * partial3 2 (fun y ↦ u s y k) (toVec3 p)) =
          convect3 (curl3 (u s) (toVec3 p)) (u s) (toVec3 p) by
            funext k; unfold convect3; ring, hfrob] at hcs
      have hnw : normSq3 (curl3 (u s) (toVec3 p)) =
          Real.sqrt (normSq3 (curl3 (u s) (toVec3 p))) *
          Real.sqrt (normSq3 (curl3 (u s) (toVec3 p))) :=
        (Real.mul_self_sqrt (normSq3_nonneg _)).symm
      calc dot3 (convect3 (curl3 (u s) (toVec3 p)) (u s) (toVec3 p)) (curl3 (u s) (toVec3 p))
          ≤ |dot3 (convect3 (curl3 (u s) (toVec3 p)) (u s) (toVec3 p)) (curl3 (u s) (toVec3 p))| :=
            le_abs_self _
        _ ≤ Real.sqrt (gradNormSq3 (u s) (toVec3 p)) * normSq3 (curl3 (u s) (toVec3 p)) := hcs
        _ = Real.sqrt (normSq3 (curl3 (u s) (toVec3 p))) *
              (Real.sqrt (gradNormSq3 (u s) (toVec3 p)) *
                Real.sqrt (normSq3 (curl3 (u s) (toVec3 p)))) := by
            nth_rw 1 [hnw]; ring
        _ ≤ W s * (Real.sqrt (gradNormSq3 (u s) (toVec3 p)) *
              Real.sqrt (normSq3 (curl3 (u s) (toVec3 p)))) :=
            mul_le_mul_of_nonneg_right (hW_bd s hs p hp)
              (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hstr_le : torusIntegral3 L (fun x ↦ dot3 (convect3 (curl3 (u s) x) (u s) x)
          (curl3 (u s) x)) ≤ 2 * W s * E s := by
      have hm := torusIntegral3_mono
        (f := fun x ↦ dot3 (convect3 (curl3 (u s) x) (u s) x) (curl3 (u s) x))
        (g := fun x ↦ W s * (Real.sqrt (gradNormSq3 (u s) x) *
          Real.sqrt (normSq3 (curl3 (u s) x))))
        hc_str ((continuousOn_const (c := W s)).mul (hc_grad_norm.mul hc_ω_norm)) hpt_bd
      rw [torusIntegral3_const_mul] at hm
      have hcs := torusIntegral3_cs
        (f := fun x ↦ Real.sqrt (gradNormSq3 (u s) x))
        (g := fun x ↦ Real.sqrt (normSq3 (curl3 (u s) x)))
        hc_grad_norm hc_ω_norm (fun _ _ ↦ Real.sqrt_nonneg _) (fun _ _ ↦ Real.sqrt_nonneg _)
      have heq1 : torusIntegral3 L (fun x ↦ Real.sqrt (gradNormSq3 (u s) x) ^ 2) =
          dissipation3 L (u s) := by
        unfold dissipation3; congr 1; funext p
        exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have heq2 : torusIntegral3 L (fun x ↦ Real.sqrt (normSq3 (curl3 (u s) x)) ^ 2) =
          torusIntegral3 L (fun x ↦ normSq3 (curl3 (u s) x)) := by
        congr 1; funext p; exact Real.sq_sqrt (normSq3_nonneg _)
      rw [heq1, heq2] at hcs
      have hdiss_eq := ns3d_enstrophy_eq_half_dissipation_torus hL.le (hu_c2 s hs)
        (hdiv_u s hs) (hdiv_d s hs) (hdiv_p s hs) (hc_grad_u s hs) hc_u_s (hc_conv_d s hs)
        (hper_u s hs) (hper_du s hs)
      rw [← hdiss_eq] at hcs
      have hsq_eq : Real.sqrt (torusIntegral3 L fun x ↦ normSq3 (curl3 (u s) x)) *
          Real.sqrt (torusIntegral3 L fun x ↦ normSq3 (curl3 (u s) x)) =
          torusIntegral3 L fun x ↦ normSq3 (curl3 (u s) x) :=
        Real.mul_self_sqrt (torusIntegral3_nonneg fun _ _ ↦ normSq3_nonneg _)
      rw [hsq_eq] at hcs
      calc torusIntegral3 L (fun x ↦ dot3 (convect3 (curl3 (u s) x) (u s) x) (curl3 (u s) x))
          ≤ W s * torusIntegral3 L (fun x ↦
              Real.sqrt (gradNormSq3 (u s) x) * Real.sqrt (normSq3 (curl3 (u s) x))) := hm
        _ ≤ W s * torusIntegral3 L (fun x ↦ normSq3 (curl3 (u s) x)) :=
            mul_le_mul_of_nonneg_left hcs hW_nn
        _ = 2 * W s * E s := by dsimp [E, enstrophy3]; ring
    dsimp [E']
    linarith [mul_nonneg hν hhd_nn]
  intro t ht
  exact bkm_single_exp_gronwall ht.1 (fun s hs ↦ hEd s ⟨hs.1, hs.2.trans ht.2⟩)
    (hW_cont.mono (Icc_subset_Icc_right ht.2)) (fun s hs ↦ hineq s ⟨hs.1, hs.2.trans ht.2⟩)

/-- **Unconditional 3D Prodi–Serrin (`2/p + 3/q = 1, q > 3`) `H¹` Regularity & Dissipation
Closure on `𝕋³`**: derived directly from the 3D incompressible Navier–Stokes PDE (`ν > 0`) via
periodic IBP (`div ω = 0`), 3-factor Hölder, the unconditional 3D Sobolev embedding
`H¹(𝕋³) ↪ L⁶(𝕋³)` (`torus_sobolev_l6_vec`), Gagliardo–Nirenberg interpolation
(`torus_gagliardo_nirenberg_interp`), weighted Young absorption (`prodi_serrin_young_absorb`),
and integrating-factor Grönwall — with **zero** assumed `C_GN`, `hineq`, or `hgron` hypotheses!
(Note: Prodi 1959 and Serrin 1962 are not yet in `docs/references.bib`; see [temam1997], Ch. III.)
-/
@[main_result, cite temam1997 "Chapter III (Prodi–Serrin 3D NS H^1 regularity on T^3)"]
theorem prodi_serrin_enstrophy_bound_torus {L ν q T δ : ℝ} (hL : 0 < L) (hν : 0 < ν)
    (hq : 3 < q) (_hT : 0 ≤ T) (hδ : 0 < δ) {u : ℝ → Vec3 → Vec3}
    (hU_cont : ContinuousOn (fun s ↦ torusLpNorm L q (fun x ↦ Real.sqrt (normSq3 (u s x))))
      (Icc 0 T))
    (hu_cont : ∀ k : Fin 3, ContinuousOn (fun q : ℝ × Tri3 ↦ u q.1 (toVec3 q.2) k)
      (Icc (-δ) (T + δ) ×ˢ torusBox L))
    (hω_cont : ∀ k : Fin 3, ContinuousOn (fun q : ℝ × Tri3 ↦ curl3 (u q.1) (toVec3 q.2) k)
      (Icc (-δ) (T + δ) ×ˢ torusBox L))
    (hωt_cont : ∀ k : Fin 3, ContinuousOn
      (fun q : ℝ × Tri3 ↦
        -convect3 (u q.1 (toVec3 q.2)) (curl3 (u q.1)) (toVec3 q.2) k +
        convect3 (curl3 (u q.1) (toVec3 q.2)) (u q.1) (toVec3 q.2) k +
        ν * laplacian3 (curl3 (u q.1)) (toVec3 q.2) k)
      (Icc (-δ) (T + δ) ×ˢ torusBox L))
    (hdu : ∀ s ∈ Icc 0 T, ∀ p ∈ torusBox L, ∀ k : Fin 3,
      DifferentiableAt ℝ (fun y ↦ u s y k) (toVec3 p))
    (hdω : ∀ s ∈ Icc 0 T, ∀ p ∈ torusBox L, ∀ k : Fin 3,
      DifferentiableAt ℝ (fun y ↦ curl3 (u s) y k) (toVec3 p))
    (hdω2 : ∀ s ∈ Icc 0 T, ∀ p ∈ torusBox L, ∀ k i : Fin 3,
      DifferentiableAt ℝ (partial3 i (fun y ↦ curl3 (u s) y k)) (toVec3 p))
    (hc_grad_u : ∀ s ∈ Icc 0 T, ∀ k i : Fin 3,
      ContinuousOn (fun p ↦ partial3 i (fun y ↦ u s y k) (toVec3 p)) (torusBox L))
    (hc_grad_ω : ∀ s ∈ Icc 0 T, ∀ k i : Fin 3,
      ContinuousOn (fun p ↦ partial3 i (fun y ↦ curl3 (u s) y k) (toVec3 p)) (torusBox L))
    (hc_lap_ω : ∀ s ∈ Icc 0 T, ∀ k i : Fin 3,
      ContinuousOn (fun p ↦ partial3 i (partial3 i (fun y ↦ curl3 (u s) y k)) (toVec3 p))
        (torusBox L))
    (hD_cont : ContinuousOn (fun s ↦ higherDissipation3 L (u s)) (Icc 0 T))
    (hper_u : ∀ s ∈ Icc 0 T, IsPeriodicVec3 L (u s))
    (hper_ω : ∀ s ∈ Icc 0 T, IsPeriodicVec3 L (curl3 (u s)))
    (hper_dω : ∀ s ∈ Icc 0 T, ∀ k i : Fin 3,
      IsPeriodic3 L (partial3 i (fun y ↦ curl3 (u s) y k)))
    (hdiv_u : ∀ s ∈ Icc 0 T, ∀ p ∈ torusBox L, div3 (u s) (toVec3 p) = 0)
    (hdiv_ω : ∀ s ∈ Icc 0 T, ∀ p ∈ torusBox L, div3 (curl3 (u s)) (toVec3 p) = 0)
    (hvort_pde : ∀ p ∈ torusBox L, ∀ s ∈ Icc (-δ) (T + δ), ∀ k : Fin 3,
      HasDerivAt (fun r ↦ curl3 (u r) (toVec3 p) k)
        (-convect3 (u s (toVec3 p)) (curl3 (u s)) (toVec3 p) k +
          convect3 (curl3 (u s) (toVec3 p)) (u s) (toVec3 p) k +
          ν * laplacian3 (curl3 (u s)) (toVec3 p) k) s) :
    let p := 2 * q / (q - 3)
    let θ := (q + 3) / (2 * q)
    let C₀ := (2 : ℝ) ^ (1 - θ) * (12 : ℝ) ^ (3 / q)
    let C₁ := 2 * (3 / L) ^ (6 / q) / ν
    let C₂ := (1 - θ) * (C₀ * (θ / (ν / 4)) ^ θ) ^ p
    let U := fun s ↦ torusLpNorm L q (fun x ↦ Real.sqrt (normSq3 (u s x)))
    ∀ t ∈ Icc 0 T,
      enstrophy3 L (u t) + (ν / 2) * ∫ s in (0 : ℝ)..t, higherDissipation3 L (u s) ≤
        enstrophy3 L (u 0) * Real.exp (∫ s in (0 : ℝ)..t, (C₁ * U s ^ 2 + C₂ * U s ^ p)) := by
  intro p θ C₀ C₁ C₂ U
  let E : ℝ → ℝ := fun s ↦ enstrophy3 L (u s)
  let D : ℝ → ℝ := fun s ↦ higherDissipation3 L (u s)
  let E' : ℝ → ℝ := fun s ↦
    torusIntegral3 L (fun x ↦ dot3 (convect3 (curl3 (u s) x) (u s) x) (curl3 (u s) x)) -
    ν * D s
  let G : ℝ → ℝ := fun s ↦ C₁ * U s ^ 2 + C₂ * U s ^ p
  have hq0 : 0 < q := by linarith
  have hq2 : 0 < q - 2 := by linarith
  have hq3 : 0 < q - 3 := by linarith
  have h3q_pos : 0 < 3 / q := div_pos (by norm_num) hq0
  have h3q_lt1 : 3 / q < 1 := (div_lt_one hq0).mpr hq
  have hp_pos : 0 < p := div_pos (by linarith) hq3
  have hEd : ∀ s ∈ Icc 0 T, HasDerivAt E (E' s) s := fun s hs ↦ by
    have hsub : Icc (s - δ) (s + δ) ⊆ Icc (-δ) (T + δ) :=
      Icc_subset_Icc (by linarith [hs.1]) (by linarith [hs.2])
    exact ns3d_enstrophy_identity_torus hL.le hδ
      (fun k ↦ (hu_cont k).mono (Set.prod_mono hsub Subset.rfl))
      (fun k ↦ (hω_cont k).mono (Set.prod_mono hsub Subset.rfl))
      (fun k ↦ (hωt_cont k).mono (Set.prod_mono hsub Subset.rfl))
      (hdu s hs) (hdω s hs) (hdω2 s hs) (hc_grad_u s hs) (hc_grad_ω s hs) (hc_lap_ω s hs)
      (hper_u s hs) (hper_ω s hs) (hper_dω s hs) (hdiv_u s hs)
      (fun x hx r hr k ↦ hvort_pde x hx r (hsub hr) k)
  have hG_cont : ContinuousOn G (Icc 0 T) :=
    (continuousOn_const.mul (hU_cont.pow 2)).add
      (continuousOn_const.mul (hU_cont.rpow_const fun _ _ ↦ Or.inr hp_pos.le))
  have hG_nn : ∀ s ∈ Icc 0 T, 0 ≤ G s := fun s _ ↦ by
    have hU_nn : 0 ≤ U s := Real.rpow_nonneg (torusIntegral3_nonneg fun _ _ ↦ by positivity) _
    have hC0_nn : 0 ≤ C₀ := mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (Real.rpow_nonneg (by norm_num) _)
    have hC1_nn : 0 ≤ C₁ := by dsimp [C₁]; positivity
    have hθ_pos : 0 < θ := by dsimp [θ]; positivity
    have h1θ_nn : 0 ≤ 1 - θ := by
      dsimp [θ]; rw [sub_nonneg, div_le_one (by linarith)]; linarith
    have hC2_nn : 0 ≤ C₂ := mul_nonneg h1θ_nn
      (Real.rpow_nonneg (mul_nonneg hC0_nn (Real.rpow_nonneg (by positivity) _)) _)
    exact add_nonneg (mul_nonneg hC1_nn (sq_nonneg _))
      (mul_nonneg hC2_nn (Real.rpow_nonneg hU_nn _))
  -- Core differential inequality: E'(s) + (ν/2) D(s) ≤ G(s) E(s)
  have hineq : ∀ s ∈ Icc 0 T, E' s + (ν / 2) * D s ≤ G s * E s := fun s hs ↦ by
    let ω := curl3 (u s)
    have hc_u_s : ∀ k : Fin 3, ContinuousOn (fun r ↦ u s (toVec3 r) k) (torusBox L) := fun k ↦
      (hu_cont k).comp (continuous_const.prodMk continuous_id).continuousOn
        fun r hr ↦ ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, hr⟩
    have hc_ω_s : ∀ k : Fin 3, ContinuousOn (fun r ↦ ω (toVec3 r) k) (torusBox L) := fun k ↦
      (hω_cont k).comp (continuous_const.prodMk continuous_id).continuousOn
        fun r hr ↦ ⟨⟨by linarith [hs.1], by linarith [hs.2]⟩, hr⟩
    have hc_un : ContinuousOn (fun r ↦ Real.sqrt (normSq3 (u s (toVec3 r)))) (torusBox L) :=
      Real.continuous_sqrt.comp_continuousOn
        ((((hc_u_s 0).mul (hc_u_s 0)).add ((hc_u_s 1).mul (hc_u_s 1))).add
          ((hc_u_s 2).mul (hc_u_s 2)))
    have hc_ωn : ContinuousOn (fun r ↦ Real.sqrt (normSq3 (ω (toVec3 r)))) (torusBox L) :=
      Real.continuous_sqrt.comp_continuousOn
        ((((hc_ω_s 0).mul (hc_ω_s 0)).add ((hc_ω_s 1).mul (hc_ω_s 1))).add
          ((hc_ω_s 2).mul (hc_ω_s 2)))
    have hc_gωn : ContinuousOn (fun r ↦ Real.sqrt (gradNormSq3 ω (toVec3 r))) (torusBox L) :=
      Real.continuous_sqrt.comp_continuousOn
        (continuousOn_finsetSum _ fun k _ ↦ continuousOn_finsetSum _ fun i _ ↦
          (hc_grad_ω s hs k i).pow 2)
    -- Step A: IBP on stretching term using div ω = 0
    have hstr_ibp :
        torusIntegral3 L (fun x ↦ dot3 (convect3 (ω x) (u s) x) (ω x)) =
          -torusIntegral3 L (fun x ↦ dot3 (u s x) (convect3 (ω x) ω x)) := by
      let S : Vec3 → Vec3 := fun y i ↦ ω y i * dot3 (u s y) (ω y)
      have hS_diff : ∀ r ∈ torusBox L, ∀ i : Fin 3,
          DifferentiableAt ℝ (fun y ↦ S y i) (toVec3 r) := fun r hr i ↦
        (hdω s hs r hr i).mul ((((hdu s hs r hr 0).mul (hdω s hs r hr 0)).add
          ((hdu s hs r hr 1).mul (hdω s hs r hr 1))).add
          ((hdu s hs r hr 2).mul (hdω s hs r hr 2)))
      have hS_c : ∀ i : Fin 3,
          ContinuousOn (fun r ↦ partial3 i (fun y ↦ S y i) (toVec3 r)) (torusBox L) := fun i ↦ by
        have hc_d : ContinuousOn (fun r ↦ dot3 (u s (toVec3 r)) (ω (toVec3 r))) (torusBox L) :=
          (((hc_u_s 0).mul (hc_ω_s 0)).add ((hc_u_s 1).mul (hc_ω_s 1))).add
            ((hc_u_s 2).mul (hc_ω_s 2))
        have hc_dd : ContinuousOn (fun r ↦ partial3 i (fun y ↦ dot3 (u s y) (ω y)) (toVec3 r))
            (torusBox L) := by
          refine (((hc_u_s 0).mul (hc_grad_ω s hs 0 i)).add
            ((hc_ω_s 0).mul (hc_grad_u s hs 0 i)) |>.add
            (((hc_u_s 1).mul (hc_grad_ω s hs 1 i)).add ((hc_ω_s 1).mul (hc_grad_u s hs 1 i))) |>.add
            (((hc_u_s 2).mul (hc_grad_ω s hs 2 i)).add
              ((hc_ω_s 2).mul (hc_grad_u s hs 2 i)))).congr fun r hr ↦ ?_
          have hu0 := hdu s hs r hr 0; have hu1 := hdu s hs r hr 1; have hu2 := hdu s hs r hr 2
          have hw0 := hdω s hs r hr 0; have hw1 := hdω s hs r hr 1; have hw2 := hdω s hs r hr 2
          unfold dot3
          rw [partial3_add_eq ((hu0.fun_mul hw0).fun_add (hu1.fun_mul hw1)) (hu2.fun_mul hw2),
              partial3_add_eq (hu0.fun_mul hw0) (hu1.fun_mul hw1),
              partial3_mul_eq hu0 hw0, partial3_mul_eq hu1 hw1, partial3_mul_eq hu2 hw2]
          dsimp only [Pi.add_apply, Pi.mul_apply]
        refine (((hc_ω_s i).mul hc_dd).add (hc_d.mul (hc_grad_ω s hs i i))).congr fun r hr ↦ ?_
        have hd_d : DifferentiableAt ℝ (fun y ↦ dot3 (u s y) (ω y)) (toVec3 r) :=
          (((hdu s hs r hr 0).mul (hdω s hs r hr 0)).add
            ((hdu s hs r hr 1).mul (hdω s hs r hr 1))).add
            ((hdu s hs r hr 2).mul (hdω s hs r hr 2))
        exact partial3_mul_eq (hdω s hs r hr i) hd_d
      have hS_per : IsPeriodicVec3 L S := fun i x j ↦ by
        dsimp [S, dot3]
        have hwi := hper_ω s hs i x j; have hu0 := hper_u s hs 0 x j
        have hu1 := hper_u s hs 1 x j; have hu2 := hper_u s hs 2 x j
        have hw0 := hper_ω s hs 0 x j; have hw1 := hper_ω s hs 1 x j
        have hw2 := hper_ω s hs 2 x j
        dsimp only [ω] at hwi hw0 hw1 hw2 ⊢
        dsimp only at hu0 hu1 hu2
        rw [hwi, hu0, hu1, hu2, hw0, hw1, hw2]
      have h0 : torusIntegral3 L (div3 S) = 0 :=
        torusIntegral3_div3_eq_zero hL.le hS_diff hS_c hS_per
      have hpt : ∀ r ∈ torusBox L,
          div3 S (toVec3 r) =
            dot3 (convect3 (ω (toVec3 r)) (u s) (toVec3 r)) (ω (toVec3 r)) +
            dot3 (u s (toVec3 r)) (convect3 (ω (toVec3 r)) ω (toVec3 r)) := fun r hr ↦ by
        have hi : ∀ i : Fin 3,
            partial3 i (fun y ↦ S y i) (toVec3 r) =
              ω (toVec3 r) i *
                ((u s (toVec3 r) 0 * partial3 i (fun y ↦ ω y 0) (toVec3 r) +
                  ω (toVec3 r) 0 * partial3 i (fun y ↦ u s y 0) (toVec3 r)) +
                 (u s (toVec3 r) 1 * partial3 i (fun y ↦ ω y 1) (toVec3 r) +
                  ω (toVec3 r) 1 * partial3 i (fun y ↦ u s y 1) (toVec3 r)) +
                 (u s (toVec3 r) 2 * partial3 i (fun y ↦ ω y 2) (toVec3 r) +
                  ω (toVec3 r) 2 * partial3 i (fun y ↦ u s y 2) (toVec3 r))) +
              dot3 (u s (toVec3 r)) (ω (toVec3 r)) * partial3 i (fun y ↦ ω y i) (toVec3 r) :=
          fun i ↦ by
            have hu0 := hdu s hs r hr 0; have hu1 := hdu s hs r hr 1; have hu2 := hdu s hs r hr 2
            have hw0 := hdω s hs r hr 0; have hw1 := hdω s hs r hr 1; have hw2 := hdω s hs r hr 2
            have hdd : DifferentiableAt ℝ (fun y ↦ dot3 (u s y) (ω y)) (toVec3 r) :=
              ((hu0.mul hw0).add (hu1.mul hw1)).add (hu2.mul hw2)
            dsimp [S]
            rw [partial3_mul_eq (hdω s hs r hr i) hdd]
            unfold dot3
            rw [partial3_add_eq ((hu0.fun_mul hw0).fun_add (hu1.fun_mul hw1)) (hu2.fun_mul hw2),
                partial3_add_eq (hu0.fun_mul hw0) (hu1.fun_mul hw1),
                partial3_mul_eq hu0 hw0, partial3_mul_eq hu1 hw1, partial3_mul_eq hu2 hw2]
        unfold div3; rw [hi 0, hi 1, hi 2]
        have hdw := hdiv_ω s hs r hr; unfold div3 at hdw
        dsimp only [dot3, convect3] at hdw ⊢
        linear_combination (u s (toVec3 r) 0 * ω (toVec3 r) 0 +
          u s (toVec3 r) 1 * ω (toVec3 r) 1 + u s (toVec3 r) 2 * ω (toVec3 r) 2) * hdw
      have hc1 : ContinuousOn (fun r ↦
          dot3 (convect3 (ω (toVec3 r)) (u s) (toVec3 r)) (ω (toVec3 r))) (torusBox L) := by
        unfold dot3 convect3
        exact (((((hc_ω_s 0).mul (hc_grad_u s hs 0 0)).add
          ((hc_ω_s 1).mul (hc_grad_u s hs 0 1))).add
          ((hc_ω_s 2).mul (hc_grad_u s hs 0 2))).mul (hc_ω_s 0)).add
          (((((hc_ω_s 0).mul (hc_grad_u s hs 1 0)).add ((hc_ω_s 1).mul (hc_grad_u s hs 1 1))).add
            ((hc_ω_s 2).mul (hc_grad_u s hs 1 2))).mul (hc_ω_s 1)) |>.add
          (((((hc_ω_s 0).mul (hc_grad_u s hs 2 0)).add ((hc_ω_s 1).mul (hc_grad_u s hs 2 1))).add
            ((hc_ω_s 2).mul (hc_grad_u s hs 2 2))).mul (hc_ω_s 2))
      have hc2 : ContinuousOn (fun r ↦
          dot3 (u s (toVec3 r)) (convect3 (ω (toVec3 r)) ω (toVec3 r))) (torusBox L) := by
        unfold dot3 convect3
        exact ((hc_u_s 0).mul ((((hc_ω_s 0).mul (hc_grad_ω s hs 0 0)).add
          ((hc_ω_s 1).mul (hc_grad_ω s hs 0 1))).add ((hc_ω_s 2).mul (hc_grad_ω s hs 0 2)))).add
          ((hc_u_s 1).mul ((((hc_ω_s 0).mul (hc_grad_ω s hs 1 0)).add
            ((hc_ω_s 1).mul (hc_grad_ω s hs 1 1))).add
            ((hc_ω_s 2).mul (hc_grad_ω s hs 1 2)))) |>.add
          ((hc_u_s 2).mul ((((hc_ω_s 0).mul (hc_grad_ω s hs 2 0)).add
            ((hc_ω_s 1).mul (hc_grad_ω s hs 2 1))).add ((hc_ω_s 2).mul (hc_grad_ω s hs 2 2))))
      have hsum : torusIntegral3 L (fun x ↦ dot3 (convect3 (ω x) (u s) x) (ω x)) +
          torusIntegral3 L (fun x ↦ dot3 (u s x) (convect3 (ω x) ω x)) = 0 := by
        rw [← torusIntegral3_add hc1 hc2]
        rw [← h0]; refine integral_congr_ae ?_
        filter_upwards [ae_mem_torusBox L] with r hr; exact (hpt r hr).symm
      linarith
    -- Step B: pointwise bound + 3-factor Hölder (q, r, 2)
    let r : ℝ := 2 * q / (q - 2)
    have hpt_bd : ∀ x : Vec3,
        -dot3 (u s x) (convect3 (ω x) ω x) ≤
          Real.sqrt (normSq3 (u s x)) *
            (Real.sqrt (normSq3 (ω x)) * Real.sqrt (gradNormSq3 ω x)) := fun x ↦ by
      have hcs := abs_dot3_le_sqrt_mul_sqrt (u s x) (convect3 (ω x) ω x)
      have hcv : normSq3 (convect3 (ω x) ω x) ≤ gradNormSq3 ω x * normSq3 (ω x) := by
        have hrow : ∀ k : Fin 3,
            convect3 (ω x) ω x k ^ 2 ≤
              (partial3 0 (fun y ↦ ω y k) x ^ 2 + partial3 1 (fun y ↦ ω y k) x ^ 2 +
                partial3 2 (fun y ↦ ω y k) x ^ 2) * normSq3 (ω x) := fun k ↦ by
          dsimp [convect3, normSq3, dot3]
          have h01 := sq_nonneg (ω x 0 * partial3 1 (fun y ↦ ω y k) x -
            ω x 1 * partial3 0 (fun y ↦ ω y k) x)
          have h02 := sq_nonneg (ω x 0 * partial3 2 (fun y ↦ ω y k) x -
            ω x 2 * partial3 0 (fun y ↦ ω y k) x)
          have h12 := sq_nonneg (ω x 1 * partial3 2 (fun y ↦ ω y k) x -
            ω x 2 * partial3 1 (fun y ↦ ω y k) x)
          nlinarith
        have hg_eq : gradNormSq3 ω x =
            (partial3 0 (fun y ↦ ω y 0) x ^ 2 + partial3 1 (fun y ↦ ω y 0) x ^ 2 +
              partial3 2 (fun y ↦ ω y 0) x ^ 2) +
            (partial3 0 (fun y ↦ ω y 1) x ^ 2 + partial3 1 (fun y ↦ ω y 1) x ^ 2 +
              partial3 2 (fun y ↦ ω y 1) x ^ 2) +
            (partial3 0 (fun y ↦ ω y 2) x ^ 2 + partial3 1 (fun y ↦ ω y 2) x ^ 2 +
              partial3 2 (fun y ↦ ω y 2) x ^ 2) := by
          unfold gradNormSq3; simp only [Fin.sum_univ_three]
        rw [hg_eq]
        change convect3 (ω x) ω x 0 * convect3 (ω x) ω x 0 +
            convect3 (ω x) ω x 1 * convect3 (ω x) ω x 1 +
            convect3 (ω x) ω x 2 * convect3 (ω x) ω x 2 ≤ _
        linarith [hrow 0, hrow 1, hrow 2,
          show convect3 (ω x) ω x 0 * convect3 (ω x) ω x 0 = convect3 (ω x) ω x 0 ^ 2 by ring,
          show convect3 (ω x) ω x 1 * convect3 (ω x) ω x 1 = convect3 (ω x) ω x 1 ^ 2 by ring,
          show convect3 (ω x) ω x 2 * convect3 (ω x) ω x 2 = convect3 (ω x) ω x 2 ^ 2 by ring]
      have hsq := Real.sqrt_le_sqrt hcv
      have hg_nn : 0 ≤ gradNormSq3 ω x := Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      rw [Real.sqrt_mul hg_nn (normSq3 (ω x))] at hsq
      calc -dot3 (u s x) (convect3 (ω x) ω x)
          ≤ |dot3 (u s x) (convect3 (ω x) ω x)| := neg_le_abs _
        _ ≤ Real.sqrt (normSq3 (u s x)) * Real.sqrt (normSq3 (convect3 (ω x) ω x)) := hcs
        _ ≤ Real.sqrt (normSq3 (u s x)) *
              (Real.sqrt (gradNormSq3 ω x) * Real.sqrt (normSq3 (ω x))) :=
            mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _)
        _ = _ := by ring
    have hc_rhs_pt : ContinuousOn (fun p ↦ Real.sqrt (normSq3 (u s (toVec3 p))) *
        (Real.sqrt (normSq3 (ω (toVec3 p))) * Real.sqrt (gradNormSq3 ω (toVec3 p))))
        (torusBox L) := hc_un.mul (hc_ωn.mul hc_gωn)
    have hstr_le : torusIntegral3 L (fun x ↦ dot3 (convect3 (ω x) (u s) x) (ω x)) ≤
        U s * torusLpNorm L r (fun x ↦ Real.sqrt (normSq3 (ω x))) * Real.sqrt (D s) := by
      rw [hstr_ibp]
      have hc_neg : ContinuousOn (fun p ↦
          -dot3 (u s (toVec3 p)) (convect3 (ω (toVec3 p)) ω (toVec3 p))) (torusBox L) := by
        unfold dot3 convect3
        exact (((hc_u_s 0).mul ((((hc_ω_s 0).mul (hc_grad_ω s hs 0 0)).add
          ((hc_ω_s 1).mul (hc_grad_ω s hs 0 1))).add ((hc_ω_s 2).mul (hc_grad_ω s hs 0 2)))).add
          ((hc_u_s 1).mul ((((hc_ω_s 0).mul (hc_grad_ω s hs 1 0)).add
            ((hc_ω_s 1).mul (hc_grad_ω s hs 1 1))).add
            ((hc_ω_s 2).mul (hc_grad_ω s hs 1 2)))) |>.add
          ((hc_u_s 2).mul ((((hc_ω_s 0).mul (hc_grad_ω s hs 2 0)).add
            ((hc_ω_s 1).mul (hc_grad_ω s hs 2 1))).add
            ((hc_ω_s 2).mul (hc_grad_ω s hs 2 2))))).neg
      have h1 : -torusIntegral3 L (fun x ↦ dot3 (u s x) (convect3 (ω x) ω x)) ≤
          torusIntegral3 L (fun x ↦ Real.sqrt (normSq3 (u s x)) *
            (Real.sqrt (normSq3 (ω x)) * Real.sqrt (gradNormSq3 ω x))) := by
        rw [← torusIntegral3_neg]
        exact torusIntegral3_mono hc_neg hc_rhs_pt fun p _ ↦ hpt_bd (toVec3 p)
      have hq_conj : q.HolderConjugate (q / (q - 1)) :=
        Real.holderConjugate_iff.mpr
          ⟨by linarith, by field_simp [hq0.ne', (by linarith : q - 1 ≠ 0)]; ring⟩
      have h2 := torusIntegral3_holder (f := fun x ↦ Real.sqrt (normSq3 (u s x)))
        (g := fun x ↦ Real.sqrt (normSq3 (ω x)) * Real.sqrt (gradNormSq3 ω x))
        hq_conj hc_un (hc_ωn.mul hc_gωn)
        (fun _ _ ↦ Real.sqrt_nonneg _)
        (fun _ _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      have hq1_pos : 0 < q - 1 := by linarith
      have hr_conj : (2 * (q - 1) / (q - 2)).HolderConjugate (2 * (q - 1) / q) :=
        Real.holderConjugate_iff.mpr
          ⟨(one_lt_div hq2).mpr (by linarith), by field_simp [hq0.ne', hq1_pos.ne', hq2.ne']; ring⟩
      have h3 := torusIntegral3_holder
        (f := fun x ↦ Real.sqrt (normSq3 (ω x)) ^ (q / (q - 1)))
        (g := fun x ↦ Real.sqrt (gradNormSq3 ω x) ^ (q / (q - 1))) hr_conj
        (hc_ωn.rpow_const fun _ _ ↦ Or.inr (div_pos hq0 hq1_pos).le)
        (hc_gωn.rpow_const fun _ _ ↦ Or.inr (div_pos hq0 hq1_pos).le)
        (fun _ _ ↦ Real.rpow_nonneg (Real.sqrt_nonneg _) _)
        (fun _ _ ↦ Real.rpow_nonneg (Real.sqrt_nonneg _) _)
      have hprod_eq : torusIntegral3 L (fun x ↦
            (Real.sqrt (normSq3 (ω x)) * Real.sqrt (gradNormSq3 ω x)) ^ (q / (q - 1))) =
          torusIntegral3 L (fun x ↦
            Real.sqrt (normSq3 (ω x)) ^ (q / (q - 1)) *
            Real.sqrt (gradNormSq3 ω x) ^ (q / (q - 1))) := by
        exact integral_congr_ae (Eventually.of_forall fun p ↦
          Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      have hpow_r : ∀ x : ℝ, 0 ≤ x →
          (x ^ (q / (q - 1))) ^ (2 * (q - 1) / (q - 2)) = |x| ^ r := fun x hx ↦ by
        rw [abs_of_nonneg hx, ← Real.rpow_mul hx]
        congr 1; dsimp [r]; field_simp [hq0.ne', hq1_pos.ne', hq2.ne']
      have hpow_2 : ∀ x : ℝ, 0 ≤ x →
          (x ^ (q / (q - 1))) ^ (2 * (q - 1) / q) = x ^ 2 := fun x hx ↦ by
        rw [← Real.rpow_mul hx, show q / (q - 1) * (2 * (q - 1) / q) = (2 : ℕ) by
          push_cast; field_simp [hq0.ne', hq1_pos.ne'], Real.rpow_natCast]
      have h3' : torusIntegral3 L (fun x ↦
            (Real.sqrt (normSq3 (ω x)) * Real.sqrt (gradNormSq3 ω x)) ^ (q / (q - 1))) ≤
          torusIntegral3 L (fun x ↦ |Real.sqrt (normSq3 (ω x))| ^ r) ^
            (1 / (2 * (q - 1) / (q - 2))) *
          D s ^ (1 / (2 * (q - 1) / q)) := by
        rw [hprod_eq]
        refine h3.trans_eq ?_
        congr 2
        · exact integral_congr_ae (Eventually.of_forall fun p ↦ hpow_r _ (Real.sqrt_nonneg _))
        · congr 1; funext x
          rw [hpow_2 _ (Real.sqrt_nonneg _)]
          exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have hD_nn : 0 ≤ D s := torusIntegral3_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hIr_nn : 0 ≤ torusIntegral3 L (fun x ↦ |Real.sqrt (normSq3 (ω x))| ^ r) :=
        torusIntegral3_nonneg fun _ _ ↦ by positivity
      have hraise := Real.rpow_le_rpow
        (torusIntegral3_nonneg fun _ _ ↦ Real.rpow_nonneg
          (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) _)
        h3' (div_pos hq1_pos hq0).le
      rw [Real.mul_rpow (Real.rpow_nonneg hIr_nn _) (Real.rpow_nonneg hD_nn _),
          ← Real.rpow_mul hIr_nn, ← Real.rpow_mul hD_nn,
          show 1 / (2 * (q - 1) / (q - 2)) * ((q - 1) / q) = 1 / r by
            dsimp [r]; field_simp [hq0.ne', hq1_pos.ne', hq2.ne'],
          show 1 / (2 * (q - 1) / q) * ((q - 1) / q) = 1 / 2 by
            field_simp [hq0.ne', hq1_pos.ne'],
          ← Real.sqrt_eq_rpow] at hraise
      have hU_eq : torusIntegral3 L (fun x ↦ Real.sqrt (normSq3 (u s x)) ^ q) ^ (1 / q) = U s := by
        dsimp [U, torusLpNorm]; congr 2; funext p
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      have h2' : torusIntegral3 L (fun x ↦ Real.sqrt (normSq3 (u s x)) *
            (Real.sqrt (normSq3 (ω x)) * Real.sqrt (gradNormSq3 ω x))) ≤
          U s * (torusLpNorm L r (fun x ↦ Real.sqrt (normSq3 (ω x))) * Real.sqrt (D s)) := by
        rw [show 1 / (q / (q - 1)) = (q - 1) / q by field_simp [hq0.ne', hq1_pos.ne'], hU_eq] at h2
        exact h2.trans (mul_le_mul_of_nonneg_left hraise
          (Real.rpow_nonneg (torusIntegral3_nonneg fun _ _ ↦ by positivity) _))
      linarith [h1, h2', show U s * (torusLpNorm L r (fun x ↦ Real.sqrt (normSq3 (ω x))) *
        Real.sqrt (D s)) = U s * torusLpNorm L r (fun x ↦ Real.sqrt (normSq3 (ω x))) *
        Real.sqrt (D s) by ring]
    -- Step C: Gagliardo–Nirenberg + 3D Sobolev + subadditivity (a+b)^{3/q} ≤ a^{3/q} + b^{3/q}
    set n2 : ℝ := torusLpNorm L 2 (fun x ↦ Real.sqrt (normSq3 (ω x)))
    set sD : ℝ := Real.sqrt (D s)
    have hE_nn : 0 ≤ E s :=
      mul_nonneg (by norm_num) (torusIntegral3_nonneg fun _ _ ↦ normSq3_nonneg _)
    have hD_nn : 0 ≤ D s := torusIntegral3_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hn2_eq : n2 = Real.sqrt (2 * E s) := by
      dsimp [n2, torusLpNorm, E, enstrophy3]
      rw [← Real.sqrt_eq_rpow]
      congr 1
      have : (2 : ℝ) * ((1 / 2 : ℝ) * torusIntegral3 L (fun x ↦ normSq3 (ω x))) =
          torusIntegral3 L (fun x ↦ normSq3 (ω x)) := by ring
      rw [this]; congr 1; funext x
      rw [abs_of_nonneg (Real.sqrt_nonneg _), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, Real.sq_sqrt (normSq3_nonneg _)]
    have hn2_nn : 0 ≤ n2 := by rw [hn2_eq]; exact Real.sqrt_nonneg _
    have hgn := torus_gagliardo_nirenberg_interp (f := fun x ↦ Real.sqrt (normSq3 (ω x)))
      hq hc_ωn (fun _ _ ↦ Real.sqrt_nonneg _)
    have hsob := torus_sobolev_l6_vec hL (hdω s hs) hc_ω_s (hc_grad_ω s hs)
    have hsubadd : (3 * L⁻¹ * n2 + 12 * sD) ^ (3 / q) ≤
        (3 * L⁻¹ * n2) ^ (3 / q) + (12 * sD) ^ (3 / q) := by
      set a := 3 * L⁻¹ * n2
      set b := 12 * sD
      have ha : 0 ≤ a := mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr hL.le)) hn2_nn
      have hb : 0 ≤ b := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
      by_cases h0 : a + b = 0
      · have ha0 : a = 0 := by linarith
        have hb0 : b = 0 := by linarith
        rw [ha0, hb0, add_zero, Real.zero_rpow h3q_pos.ne']
        norm_num
      · have hs : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h0)
        have hle : ∀ {x : ℝ}, 0 ≤ x → x ≤ a + b →
            x / (a + b) ≤ (x / (a + b)) ^ (3 / q) := fun {x} hx hxs ↦ by
          by_cases hx0 : x = 0
          · rw [hx0, zero_div, Real.zero_rpow h3q_pos.ne']
          · have hxp : 0 < x / (a + b) := div_pos (lt_of_le_of_ne hx (Ne.symm hx0)) hs
            calc x / (a + b) = (x / (a + b)) ^ (1 : ℝ) := (Real.rpow_one _).symm
              _ ≤ (x / (a + b)) ^ (3 / q) :=
                  Real.rpow_le_rpow_of_exponent_ge hxp ((div_le_one hs).mpr hxs) h3q_lt1.le
        have h1 : 1 ≤ (a / (a + b)) ^ (3 / q) + (b / (a + b)) ^ (3 / q) := by
          have hsum : a / (a + b) + b / (a + b) = 1 := by rw [← add_div, div_self hs.ne']
          linarith [hle ha (by linarith), hle hb (by linarith)]
        have hmul := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hs.le (3 / q))
        rwa [one_mul, add_mul, ← Real.mul_rpow (div_nonneg ha hs.le) hs.le,
          ← Real.mul_rpow (div_nonneg hb hs.le) hs.le,
          div_mul_cancel₀ _ hs.ne', div_mul_cancel₀ _ hs.ne'] at hmul
    have hU_nn : 0 ≤ U s := Real.rpow_nonneg (torusIntegral3_nonneg fun _ _ ↦ by positivity) _
    have hcomb : torusIntegral3 L (fun x ↦ dot3 (convect3 (ω x) (u s) x) (ω x)) ≤
        U s * ((3 / L) ^ (3 / q) * n2 * sD) +
        C₀ * U s * E s ^ (1 - θ) * D s ^ θ := by
      have h1 : torusLpNorm L r (fun x ↦ Real.sqrt (normSq3 (ω x))) ≤
          n2 ^ (1 - 3 / q) * ((3 * L⁻¹ * n2) ^ (3 / q) + (12 * sD) ^ (3 / q)) :=
        hgn.trans (mul_le_mul_of_nonneg_left
          ((Real.rpow_le_rpow (Real.rpow_nonneg
            (torusIntegral3_nonneg fun _ _ ↦ by positivity) _) hsob h3q_pos.le).trans hsubadd)
          (Real.rpow_nonneg hn2_nn _))
      have ht1 : n2 ^ (1 - 3 / q) * (3 * L⁻¹ * n2) ^ (3 / q) = (3 / L) ^ (3 / q) * n2 := by
        rw [show 3 * L⁻¹ = 3 / L by ring,
          Real.mul_rpow (div_nonneg (by norm_num) hL.le) hn2_nn,
          ← mul_assoc, mul_comm (n2 ^ (1 - 3 / q)), mul_assoc,
          ← Real.rpow_add_of_nonneg hn2_nn (by linarith) h3q_pos.le,
          show (1 - 3 / q) + 3 / q = 1 by ring, Real.rpow_one]
      have ht2 : n2 ^ (1 - 3 / q) * (12 * sD) ^ (3 / q) * sD =
          C₀ * E s ^ (1 - θ) * D s ^ θ := by
        have h1θ_eq : 1 - θ = (1 - 3 / q) / 2 := by
          dsimp [θ]; field_simp [hq0.ne']; ring
        have hθ_eq : θ = (3 / q + 1) / 2 := by
          dsimp [θ]; field_simp [hq0.ne']; ring
        rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _), hn2_eq,
          Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
          ← Real.rpow_mul hD_nn, Real.mul_rpow (by norm_num) hE_nn,
          show (1 / 2 : ℝ) * (1 - 3 / q) = 1 - θ by linarith [h1θ_eq],
          show (1 / 2 : ℝ) * (3 / q) = 3 / (2 * q) by ring]
        calc ((2 : ℝ) ^ (1 - θ) * E s ^ (1 - θ)) *
              ((12 : ℝ) ^ (3 / q) * D s ^ (3 / (2 * q))) * sD
            = ((2 : ℝ) ^ (1 - θ) * E s ^ (1 - θ)) *
                ((12 : ℝ) ^ (3 / q) * D s ^ (3 / (2 * q))) * D s ^ (1 / 2 : ℝ) := by
              dsimp [sD]; rw [Real.sqrt_eq_rpow]
          _ = ((2 : ℝ) ^ (1 - θ) * (12 : ℝ) ^ (3 / q)) * E s ^ (1 - θ) *
                (D s ^ (3 / (2 * q)) * D s ^ (1 / 2 : ℝ)) := by ring
          _ = C₀ * E s ^ (1 - θ) * D s ^ θ := by
              rw [← Real.rpow_add_of_nonneg hD_nn (by positivity) (by norm_num),
                show 3 / (2 * q) + (1 / 2 : ℝ) = θ by dsimp [θ]; field_simp [hq0.ne']; ring]
      have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hU_nn)
        (Real.sqrt_nonneg (D s))
      refine hstr_le.trans (hmul.trans_eq ?_)
      rw [mul_add, mul_add, add_mul, ht1]
      have h2 := congrArg (U s * ·) ht2
      dsimp only [sD] at h2 ⊢
      linarith [h2]
    -- Step D: Absorb (ν/4) D into term 1 (AM–GM) and term 2 (prodi_serrin_young_absorb)
    have hterm1 : U s * ((3 / L) ^ (3 / q) * n2 * sD) ≤ (ν / 4) * D s + C₁ * U s ^ 2 * E s := by
      have hn2_sq : n2 ^ 2 = 2 * E s := by rw [hn2_eq, Real.sq_sqrt (by linarith)]
      have hsD_sq : sD ^ 2 = D s := Real.sq_sqrt hD_nn
      have ham := sq_nonneg (Real.sqrt (ν / 4) * sD -
        ((3 / L) ^ (3 / q) * U s * n2) / (2 * Real.sqrt (ν / 4)))
      have hsq_c : ((3 / L) ^ (3 / q)) ^ 2 = (3 / L) ^ (6 / q) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (by norm_num) hL.le)]
        congr 1; ring
      have hν4 : 0 < Real.sqrt (ν / 4) := Real.sqrt_pos.mpr (by linarith)
      have hexp : (Real.sqrt (ν / 4) * sD -
            ((3 / L) ^ (3 / q) * U s * n2) / (2 * Real.sqrt (ν / 4))) ^ 2 =
          (ν / 4) * D s - U s * ((3 / L) ^ (3 / q) * n2 * sD) +
          ((3 / L) ^ (6 / q) * U s ^ 2 * (2 * E s)) / ν := by
        rw [sub_sq, mul_pow, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ ν / 4), hsD_sq,
          div_pow, mul_pow, mul_pow, hsq_c, hn2_sq,
          show (2 * Real.sqrt (ν / 4)) ^ 2 = ν by
            rw [mul_pow, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ ν / 4)]; ring]
        field_simp [hν4.ne']
      have hC1_eq : ((3 / L) ^ (6 / q) * U s ^ 2 * (2 * E s)) / ν = C₁ * U s ^ 2 * E s := by
        dsimp [C₁]; ring
      linarith [ham, hexp, hC1_eq]
    have hterm2 : C₀ * U s * E s ^ (1 - θ) * D s ^ θ ≤ (ν / 4) * D s + C₂ * U s ^ p * E s := by
      have hC0_nn : 0 ≤ C₀ := mul_nonneg (Real.rpow_nonneg (by norm_num) _)
        (Real.rpow_nonneg (by norm_num) _)
      have hy := prodi_serrin_young_absorb (half_pos hν) hq hC0_nn hU_nn hE_nn hD_nn
      simpa only [show (ν / 2) / 2 = ν / 4 by ring] using hy
    dsimp [E', G]
    linarith [hcomb, hterm1, hterm2]
  -- Step E: Integrating-factor Grönwall yields E(t) + (ν/2) ∫₀ᵗ D(s) ds ≤ E(0) exp(∫₀ᵗ G(s) ds)
  intro t ht
  let A : ℝ → ℝ := fun s ↦ ∫ r in (0 : ℝ)..s, G r
  have hfinal : E t + (ν / 2) * ∫ s in (0 : ℝ)..t, D s ≤ E 0 * Real.exp (A t) := by
    let ψ : ℝ → ℝ := fun r ↦
      E r * Real.exp (-A r) + (ν / 2) * ∫ τ in (0 : ℝ)..r, D τ * Real.exp (-A τ)
    have hG_int_t : IntegrableOn G (uIcc 0 t) volume := by
      rw [uIcc_of_le ht.1]; exact (hG_cont.mono (Icc_subset_Icc_right ht.2)).integrableOn_Icc
    have hA_c : ContinuousOn A (Icc 0 t) := by
      have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) hG_int_t
      rwa [uIcc_of_le ht.1] at h
    have hA_di : ∀ s ∈ Ioo 0 t, HasDerivAt A (G s) s := fun s hs ↦
      intervalIntegral.integral_hasDerivAt_right
        ((hG_cont.mono (Icc_subset_Icc_right (hs.2.le.trans ht.2))).intervalIntegrable_of_Icc
          (μ := volume) hs.1.le)
        ⟨Ioo 0 t, Ioo_mem_nhds hs.1 hs.2,
          (hG_cont.mono (Ioo_subset_Icc_self.trans
            (Icc_subset_Icc_right ht.2))).aestronglyMeasurable
            measurableSet_Ioo⟩
        (hG_cont.continuousAt (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2)))
    have hDE_c : ContinuousOn (fun τ ↦ D τ * Real.exp (-A τ)) (Icc 0 t) :=
      (hD_cont.mono (Icc_subset_Icc_right ht.2)).mul
        (Real.continuous_exp.comp_continuousOn hA_c.neg)
    have hDE_int : IntegrableOn (fun τ ↦ D τ * Real.exp (-A τ)) (uIcc 0 t) volume := by
      rw [uIcc_of_le ht.1]; exact hDE_c.integrableOn_Icc
    have hDE_prim_c : ContinuousOn (fun r ↦ ∫ τ in (0 : ℝ)..r, D τ * Real.exp (-A τ))
        (Icc 0 t) := by
      have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) hDE_int
      rwa [uIcc_of_le ht.1] at h
    have hDE_di : ∀ s ∈ Ioo 0 t,
        HasDerivAt (fun r ↦ ∫ τ in (0 : ℝ)..r, D τ * Real.exp (-A τ))
          (D s * Real.exp (-A s)) s := fun s hs ↦
      intervalIntegral.integral_hasDerivAt_right
        ((hDE_c.mono (Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc
          (μ := volume) hs.1.le)
        ⟨Ioo 0 t, Ioo_mem_nhds hs.1 hs.2,
          (hDE_c.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
        (hDE_c.continuousAt (Icc_mem_nhds hs.1 hs.2))
    have hψ_c : ContinuousOn ψ (Icc 0 t) :=
      (((show ContinuousOn E (Icc 0 t) from fun s hs ↦
          (hEd s ⟨hs.1, hs.2.trans ht.2⟩).continuousAt.continuousWithinAt)).mul
        (Real.continuous_exp.comp_continuousOn hA_c.neg)).add
        (continuousOn_const.mul hDE_prim_c)
    have hψ_di : ∀ s ∈ Ioo 0 t,
        HasDerivAt ψ (Real.exp (-A s) * (E' s + (ν / 2) * D s - G s * E s)) s := fun s hs ↦
      (((hEd s ⟨hs.1.le, hs.2.le.trans ht.2⟩).mul ((hA_di s hs).neg.exp)).add
        ((hDE_di s hs).const_mul (ν / 2))).congr_deriv (by simp only [Pi.neg_apply]; ring)
    have hψ_anti : AntitoneOn ψ (Icc 0 t) :=
      antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hψ_c
        (fun s hs ↦ by
          rw [interior_Icc] at hs; exact (hψ_di s hs).differentiableAt.differentiableWithinAt)
        fun s hs ↦ by
          rw [interior_Icc] at hs; rw [(hψ_di s hs).deriv]
          exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
            (sub_nonpos.mpr (hineq s ⟨hs.1.le, hs.2.le.trans ht.2⟩))
    have hle := hψ_anti ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
    dsimp [ψ] at hle
    have hA0 : A 0 = 0 := intervalIntegral.integral_same
    rw [hA0, neg_zero, Real.exp_zero, mul_one, intervalIntegral.integral_same, mul_zero,
      add_zero] at hle
    have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (A t)).le
    have h1 : E t * Real.exp (-A t) * Real.exp (A t) = E t := by
      rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    have h2 : ∫ τ in (0 : ℝ)..t, D τ ≤
        (∫ τ in (0 : ℝ)..t, D τ * Real.exp (-A τ)) * Real.exp (A t) := by
      rw [← intervalIntegral.integral_mul_const]
      refine intervalIntegral.integral_mono_on ht.1
        ((hD_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
        (((hDE_c.mul continuousOn_const)).intervalIntegrable_of_Icc ht.1) fun τ hτ ↦ ?_
      have hD_nn : 0 ≤ D τ := torusIntegral3_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hA_le : A τ ≤ A t := by
        have hdiff : A t - A τ = ∫ r in τ..t, G r := by
          dsimp [A]
          have := intervalIntegral.integral_add_adjacent_intervals
            ((hG_cont.mono (Icc_subset_Icc_right (hτ.2.trans ht.2))).intervalIntegrable_of_Icc
              (μ := volume) hτ.1)
            ((hG_cont.mono (Icc_subset_Icc hτ.1 ht.2)).intervalIntegrable_of_Icc
              (μ := volume) hτ.2)
          linarith
        have hnn : 0 ≤ ∫ r in τ..t, G r :=
          intervalIntegral.integral_nonneg hτ.2 fun r hr ↦
            hG_nn r ⟨hτ.1.trans hr.1, hr.2.trans ht.2⟩
        linarith
      rw [mul_assoc, ← Real.exp_add]
      have he : 1 ≤ Real.exp (-A τ + A t) := Real.one_le_exp (by linarith)
      nlinarith
    linarith [hmul, h1, mul_le_mul_of_nonneg_left h2 (half_pos hν).le]
  exact hfinal

end OptimizationDynamics.PDE.Parabolic.ProdiSerrin3DNS
