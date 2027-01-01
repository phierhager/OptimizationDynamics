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
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.MeasureTheory.Group.Measure
import OptimizationDynamics.Meta.Provenance

/-!
# 3D Navier–Stokes & Euler: Vorticity Stretching, Helicity, BKM & Prodi–Serrin Regularity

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
   - `prodi_serrin_enstrophy_bound_torus`: smooth periodic 3D NS Prodi–Serrin (`2/p + 3/q = 1`,
     `q > 3`) `H¹` regularity & higher-dissipation closure derived directly from the 3D NS PDE.
6. **Weak-Solution Prodi–Serrin Theory (`2/p + 3/q = 1`, `3 < q ≤ ∞`) on `𝕋³`**:
   - Genuine essential-supremum `torusLinfNorm`, `L¹` integral Grönwall inequalities
     (`integral_gronwall_l1`, `integral_gronwall_dissipation_l1`) with NO `ContinuousOn` or
     `HasDerivAt` hypotheses, and periodic `H²` equivalence `∫ |∇²u|² = ∫ |∇ω|²`.
   - Periodic weak Sobolev space `MemPeriodicW12` / `MemPeriodicW12Vec`, periodic mollification
     contraction (`torusMollify_lq_le`, `torusMollify_linf_le`), unconditional weak
     `W^{1,2}(𝕋³) ↪ L⁶(𝕋³)` (`torus_sobolev_l6_w12_scalar`, `torus_sobolev_l6_w12_vec`), and
     measurable Gagliardo–Nirenberg interpolation (`torus_gagliardo_nirenberg_interp_meas`).
   - Weak trilinear convection bounds (`prodi_serrin_trilinear_bound_w12` for `3 < q < ∞` and
     `prodi_serrin_trilinear_bound_w12_linf` for `q = ∞, p = 2`), relative energy inequality
     (`leray_hopf_relative_energy_ineq`), and **Ladyzhenskaya–Prodi–Serrin weak–strong stability &
     uniqueness** (`prodi_serrin_weak_strong_uniqueness`,
     `prodi_serrin_weak_strong_uniqueness_linf`) for Bochner `L^p(0, T; L^q(𝕋³))` (`3 < q ≤ ∞`).
   - Integral (non-smooth in time) Prodi–Serrin `L^∞_t H¹ ∩ L²_t H²` closures for `3 < q < ∞` and
     endpoint `q = ∞, p = 2`, linearized (Oseen) vorticity enstrophy closures, and the
     **weak-solution Prodi–Serrin bootstrap** (`prodi_serrin_weak_regularity_torus`,
     `prodi_serrin_weak_regularity_linf_torus`).

## References
* Verified keys in `docs/references.bib`: `bkm1984`, `prodi1959`, `serrin1962`, `temam1997`,
  `temam2001`, `evans2010`, `brezis2011`.
  (Note: the critical endpoint `q = 3, p = ∞` is Escauriaza–Seregin–Šverák 2003, which is not
  covered here.)
-/

@[expose] public section

set_option linter.style.longFile 7000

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

/-- **Exact 3D identity `div(∇ × u) = 0`** (via Schwarz symmetry of `D²u`)! Ref: [temam1997]. -/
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

/-- **Exact 3D identity `∇ × (∇p) = 0`** (via Schwarz symmetry of `D²p`)! Ref: [temam1997]. -/
@[main_result, cite temam1997 "Chapter I (Irrotational gradient field)"]
theorem curl3_grad3_eq_zero {p : Vec3 → ℝ} {x : Vec3} (hp : ContDiffAt ℝ 2 p x) :
    curl3 (grad3 p) x = 0 := by
  ext i; fin_cases i
  · simp [curl3, grad3, partial3_comm (i := 1) (j := 2) hp]
  · simp [curl3, grad3, partial3_comm (i := 2) (j := 0) hp]
  · simp [curl3, grad3, partial3_comm (i := 0) (j := 1) hp]

/-- **Exact 3D Lamb vector-calculus identity**:
**`(u · ∇) u = (∇ × u) × u + ½ ∇(‖u‖²)`** for ALL differentiable `u : ℝ³ → ℝ³`! Ref: [temam1997]. -/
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
`|⟨(ω · ∇) u, ω⟩| ≤ ‖∇u‖_F * ‖ω‖²` (for ANY velocity gradient matrix `J : Fin 3 → Fin 3 → ℝ`)!
Adapted from [bkm1984]; differs from the cited statement in formalization scope. -/
@[main_result, cite bkm1984 "Section 1 (3D enstrophy stretching bound)" (relation := adapted)]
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
from `E'(s) ≤ C * M(s) * E(s)` on `[0, t]`, proves **`E t ≤ E 0 * exp(C * ∫₀ᵗ M)`**!
Adapted from [bkm1984]; differs from the cited statement in formalization scope. -/
@[main_result, cite bkm1984 "Section 1 (Grönwall enstrophy closure)" (relation := adapted)]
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
**`e + E t ≤ (e + E 0) ^ exp(C * ∫₀ᵗ W(s) ds)`**!
Adapted from [bkm1984]; differs from the cited statement in formalization scope. -/
@[main_result, cite bkm1984 "Main Theorem, p. 62 (double-exponential bound)" (relation := adapted)]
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

/-- **Prodi–Serrin (`2 / p + 3 / q = 1, q > 3`) exact exponent identities**.
Adapted from [prodi1959]; differs from the cited statement in formalization scope. -/
@[main_result, cite prodi1959 "p. 174 (scaling exponents 2/p + 3/q = 1)" (relation := adapted)]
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
**`C₀ * U * E^{(q - 3)/(2 q)} * D^{(q + 3)/(2 q)} ≤ (ν / 2) * D + C_{ν,q} * U^p * E`**!
Adapted from [prodi1959]; differs from the cited statement in formalization scope. -/
@[main_result, cite prodi1959 "p. 175 (Young absorption estimate)" (relation := adapted)]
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
See [bkm1984] (for `H¹` enstrophy continuation) and [temam1997], Chapter II.
Adapted; differs from [bkm1984] in formalization scope. -/
@[main_result, cite bkm1984 "Section 1 (H^1 enstrophy bound)" (relation := adapted)]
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
See [prodi1959], [serrin1962], and [temam2001], Chapter III.
Adapted; differs from [serrin1962] in formalization scope. -/
@[main_result, cite serrin1962 "Section 3 (smooth periodic H^1 estimate)" (relation := adapted)]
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

/-! ### Part 6: Weak-Solution Prodi–Serrin Theory (`2/p + 3/q = 1`, `3 < q ≤ ∞`) on `𝕋³` -/

/-! #### 6A: Periodic `L^∞` Norm, `eLpNorm` Bridge, `H²` Equivalence & `L¹` Integral Grönwall -/

open scoped ENNReal NNReal Convolution

/-- Essential-supremum `L^∞(𝕋³)` norm `‖f‖_{L^∞(𝕋³)}` on `torusMeas L`. -/
noncomputable def torusLinfNorm (L : ℝ) (f : Vec3 → ℝ) : ℝ :=
  (eLpNorm (fun p ↦ f (toVec3 p)) ⊤ (torusMeas L)).toReal

lemma torusLinfNorm_nonneg (L : ℝ) (f : Vec3 → ℝ) : 0 ≤ torusLinfNorm L f :=
  ENNReal.toReal_nonneg

lemma ae_abs_le_torusLinfNorm {L : ℝ} {f : Vec3 → ℝ}
    (hf : MemLp (fun p ↦ f (toVec3 p)) ⊤ (torusMeas L)) :
    ∀ᵐ p : Tri3 ∂torusMeas L, |f (toVec3 p)| ≤ torusLinfNorm L f := by
  have hae := ae_le_eLpNormEssSup (f := fun p ↦ f (toVec3 p)) (μ := torusMeas L)
  have hlt : eLpNormEssSup (fun p ↦ f (toVec3 p)) (torusMeas L) ≠ ∞ := by
    have := hf.eLpNorm_lt_top
    rw [eLpNorm_exponent_top hf.aestronglyMeasurable] at this
    exact this.ne
  filter_upwards [hae] with p hp
  have h := ENNReal.toReal_mono hlt hp
  unfold torusLinfNorm
  rw [eLpNorm_exponent_top hf.aestronglyMeasurable]
  simpa [Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] using h

lemma torusLinfNorm_le_of_ae_bound {L M : ℝ} {f : Vec3 → ℝ} (hM : 0 ≤ M)
    (hf_m : AEStronglyMeasurable (fun p ↦ f (toVec3 p)) (torusMeas L))
    (hbd : ∀ᵐ p : Tri3 ∂torusMeas L, |f (toVec3 p)| ≤ M) :
    torusLinfNorm L f ≤ M := by
  unfold torusLinfNorm
  rw [eLpNorm_exponent_top hf_m]
  have hle : eLpNormEssSup (fun p ↦ f (toVec3 p)) (torusMeas L) ≤ ENNReal.ofReal M :=
    eLpNormEssSup_le_of_ae_enorm_bound (by
      filter_upwards [hbd] with p hp
      rw [Real.enorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal hp)
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rwa [ENNReal.toReal_ofReal hM] at this

lemma torusLpNorm_nonneg (L p : ℝ) (f : Vec3 → ℝ) : 0 ≤ torusLpNorm L p f := by
  unfold torusLpNorm
  exact Real.rpow_nonneg (torusIntegral3_nonneg fun _ _ ↦ by positivity) _

lemma torusLpNorm_eq_eLpNorm_toReal {L p : ℝ} (hp : 0 < p) {f : Vec3 → ℝ}
    (hf : MemLp (fun q ↦ f (toVec3 q)) (ENNReal.ofReal p) (torusMeas L)) :
    torusLpNorm L p f =
      (eLpNorm (fun q ↦ f (toVec3 q)) (ENNReal.ofReal p) (torusMeas L)).toReal := by
  have hne0 : ENNReal.ofReal p ≠ 0 := by simp [hp]
  have hne_top : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hne0 hne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hp.le]
  have hint : Integrable (fun q : Tri3 ↦ |f (toVec3 q)| ^ p) (torusMeas L) := by
    have h1 := hf.integrable_norm_rpow hne0 hne_top
    simpa [ENNReal.toReal_ofReal hp.le, Real.norm_eq_abs] using h1
  have hl : ∫⁻ q : Tri3, ‖f (toVec3 q)‖ₑ ^ p ∂torusMeas L =
      ENNReal.ofReal (∫ q : Tri3, |f (toVec3 q)| ^ p ∂torusMeas L) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ by positivity)]
    congr 1; funext q
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  have hnn : 0 ≤ ∫ q : Tri3, |f (toVec3 q)| ^ p ∂torusMeas L :=
    integral_nonneg fun _ ↦ by positivity
  unfold torusLpNorm torusIntegral3
  rw [hl, ENNReal.ofReal_rpow_of_nonneg hnn (div_pos one_pos hp).le,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hnn _)]

/-- Squared Frobenius norm of the Hessian `|∇²u(x)|² = ∑_{k,i,j} (∂_i ∂_j u_k(x))²`. -/
noncomputable def hessianNormSq3 (u : Vec3 → Vec3) (x : Vec3) : ℝ :=
  ∑ k : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
    partial3 i (partial3 j (fun y ↦ u y k)) x ^ 2

/-- **Exact periodic `H²` equivalence on `𝕋³`**: for any `C³`, `L`-periodic divergence-free
vector field `u`, `∫_{𝕋³} |∇²u|² dx = ∫_{𝕋³} |∇(∇ × u)|² dx` (`higherDissipation3 L u`).
Thus bounding `higherDissipation3` directly controls the full `H²(𝕋³)` seminorm!
See [temam2001], Chapter I. Adapted; differs from [temam2001] in formalization scope. -/
@[main_result, cite temam2001 "Chapter I (Periodic H^2 norm equals H^1 vorticity norm)"
  (relation := adapted)]
theorem torusIntegral3_hessian_eq_higherDissipation {L : ℝ} (hL : 0 ≤ L) {u : Vec3 → Vec3}
    (hu_c3 : ∀ p ∈ torusBox L, ∀ k : Fin 3, ContDiffAt ℝ 3 (fun y ↦ u y k) (toVec3 p))
    (hdiv_p : ∀ p ∈ torusBox L, ∀ j k : Fin 3,
      partial3 k (div3 (fun y ↦ fun m ↦ partial3 j (fun z ↦ u z m) y)) (toVec3 p) = 0)
    (hdiv_zero : ∀ p ∈ torusBox L, ∀ j : Fin 3,
      div3 (fun y ↦ fun m ↦ partial3 j (fun z ↦ u z m) y) (toVec3 p) = 0)
    (hc2 : ∀ k i j : Fin 3,
      ContinuousOn (fun p ↦ partial3 i (partial3 j (fun y ↦ u y k)) (toVec3 p)) (torusBox L))
    (hc1 : ∀ k j : Fin 3,
      ContinuousOn (fun p ↦ partial3 j (fun y ↦ u y k) (toVec3 p)) (torusBox L))
    (hc_conv : ∀ j i : Fin 3,
      let vj : Vec3 → Vec3 := fun y m ↦ partial3 j (fun z ↦ u z m) y
      ContinuousOn (fun p ↦ partial3 i (fun y ↦ convect3 (vj y) vj y i) (toVec3 p))
        (torusBox L))
    (hper_du : ∀ k j : Fin 3, IsPeriodic3 L (partial3 j (fun y ↦ u y k)))
    (hper_d2u : ∀ k i j : Fin 3,
      IsPeriodic3 L (partial3 i (partial3 j (fun y ↦ u y k)))) :
    torusIntegral3 L (hessianNormSq3 u) = higherDissipation3 L u := by
  have hj_eq : ∀ j : Fin 3,
      torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3,
        partial3 i (partial3 j (fun y ↦ u y k)) x ^ 2) =
      torusIntegral3 L (fun x ↦ ∑ k : Fin 3,
        partial3 j (fun y ↦ curl3 u y k) x ^ 2) := fun j ↦ by
    let vj : Vec3 → Vec3 := fun y m ↦ partial3 j (fun z ↦ u z m) y
    have hvj_c2 : ∀ p ∈ torusBox L, ∀ m : Fin 3,
        ContDiffAt ℝ 2 (fun y ↦ vj y m) (toVec3 p) := fun p hp m ↦ by
      have hfd := (hu_c3 p hp m).fderiv_right (m := 2) (by norm_num)
      exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).contDiff.contDiffAt.comp
        (toVec3 p) hfd
    have hcurl_comm : ∀ p ∈ torusBox L, ∀ k : Fin 3,
        curl3 vj (toVec3 p) k = partial3 j (fun y ↦ curl3 u y k) (toVec3 p) := fun p hp k ↦ by
      have hdm : ∀ m i : Fin 3,
          DifferentiableAt ℝ (partial3 i (fun y ↦ u y m)) (toVec3 p) := fun m i ↦
        diffAt_partial3 ((hu_c3 p hp m).of_le (by norm_num))
      have hcm : ∀ m i : Fin 3,
          partial3 i (partial3 j (fun y ↦ u y m)) (toVec3 p) =
            partial3 j (partial3 i (fun y ↦ u y m)) (toVec3 p) := fun m i ↦
        partial3_comm ((hu_c3 p hp m).of_le (by norm_num))
      fin_cases k <;>
        simp only [curl3, vj, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
      · rw [partial3_sub (hdm 2 1) (hdm 1 2), hcm 2 1, hcm 1 2]
      · rw [partial3_sub (hdm 0 2) (hdm 2 0), hcm 0 2, hcm 2 0]
      · rw [partial3_sub (hdm 1 0) (hdm 0 1), hcm 1 0, hcm 0 1]
    have hdiv_d : ∀ p ∈ torusBox L, DifferentiableAt ℝ (div3 vj) (toVec3 p) := fun p hp ↦ by
      have hd2 : ∀ m i : Fin 3,
          DifferentiableAt ℝ (partial3 i (fun y ↦ vj y m)) (toVec3 p) := fun m i ↦
        diffAt_partial3 (hvj_c2 p hp m)
      exact ((hd2 0 0).add (hd2 1 1)).add (hd2 2 2)
    have h := ns3d_enstrophy_eq_half_dissipation_torus hL (u := vj)
      hvj_c2 (fun p hp ↦ hdiv_zero p hp j) hdiv_d (fun p hp k ↦ hdiv_p p hp j k)
      (fun k i ↦ hc2 k i j) (fun k ↦ hc1 k j) (hc_conv j)
      (fun k ↦ hper_du k j) (fun k i ↦ hper_d2u k i j)
    have hns : torusIntegral3 L (fun x ↦ normSq3 (curl3 vj x)) =
        torusIntegral3 L (fun x ↦ ∑ k : Fin 3, partial3 j (fun y ↦ curl3 u y k) x ^ 2) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_mem_torusBox L] with p hp
      dsimp only [normSq3, dot3]
      rw [hcurl_comm p hp 0, hcurl_comm p hp 1, hcurl_comm p hp 2, Fin.sum_univ_three]
      ring
    rw [hns] at h
    exact h.symm
  have hL_eq : torusIntegral3 L (hessianNormSq3 u) =
      ∑ j : Fin 3, torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3,
        partial3 i (partial3 j (fun y ↦ u y k)) x ^ 2) := by
    unfold torusIntegral3
    have hrw : (fun p : Tri3 ↦ hessianNormSq3 u (toVec3 p)) = fun p ↦
        ∑ j : Fin 3, ∑ k : Fin 3, ∑ i : Fin 3,
          partial3 i (partial3 j (fun y ↦ u y k)) (toVec3 p) ^ 2 := by
      funext p; unfold hessianNormSq3; simp only [Fin.sum_univ_three]; ring
    rw [hrw]
    exact integral_finsetSum _ fun j _ ↦
      integrable_torusMeas_of_continuousOn
        (f := fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3,
          partial3 i (partial3 j (fun y ↦ u y k)) x ^ 2)
        (continuousOn_finsetSum _ fun k _ ↦ continuousOn_finsetSum _ fun i _ ↦ (hc2 k i j).pow 2)
  have hc_curl_j : ∀ k j : Fin 3,
      ContinuousOn (fun p ↦ partial3 j (fun y ↦ curl3 u y k) (toVec3 p)) (torusBox L) :=
    fun k j ↦ by
      have hc_base : ∀ m i : Fin 3,
          ContinuousOn (fun p ↦ partial3 j (partial3 i (fun y ↦ u y m)) (toVec3 p))
            (torusBox L) := fun m i ↦
        (hc2 m i j).congr fun p hp ↦
          (partial3_comm ((hu_c3 p hp m).of_le (by norm_num))).symm
      fin_cases k
      · refine ((hc_base 2 1).sub (hc_base 1 2)).congr fun p hp ↦ ?_
        have hdm : ∀ m i : Fin 3,
            DifferentiableAt ℝ (partial3 i (fun y ↦ u y m)) (toVec3 p) := fun m i ↦
          diffAt_partial3 ((hu_c3 p hp m).of_le (by norm_num))
        exact partial3_sub (hdm 2 1) (hdm 1 2)
      · refine ((hc_base 0 2).sub (hc_base 2 0)).congr fun p hp ↦ ?_
        have hdm : ∀ m i : Fin 3,
            DifferentiableAt ℝ (partial3 i (fun y ↦ u y m)) (toVec3 p) := fun m i ↦
          diffAt_partial3 ((hu_c3 p hp m).of_le (by norm_num))
        exact partial3_sub (hdm 0 2) (hdm 2 0)
      · refine ((hc_base 1 0).sub (hc_base 0 1)).congr fun p hp ↦ ?_
        have hdm : ∀ m i : Fin 3,
            DifferentiableAt ℝ (partial3 i (fun y ↦ u y m)) (toVec3 p) := fun m i ↦
          diffAt_partial3 ((hu_c3 p hp m).of_le (by norm_num))
        exact partial3_sub (hdm 1 0) (hdm 0 1)
  have hR_eq : higherDissipation3 L u =
      ∑ j : Fin 3, torusIntegral3 L (fun x ↦ ∑ k : Fin 3,
        partial3 j (fun y ↦ curl3 u y k) x ^ 2) := by
    unfold higherDissipation3 torusIntegral3
    have hrw : (fun p : Tri3 ↦ gradNormSq3 (curl3 u) (toVec3 p)) = fun p ↦
        ∑ j : Fin 3, ∑ k : Fin 3, partial3 j (fun y ↦ curl3 u y k) (toVec3 p) ^ 2 := by
      funext p; unfold gradNormSq3; simp only [Fin.sum_univ_three]; ring
    rw [hrw]
    exact integral_finsetSum _ fun j _ ↦
      integrable_torusMeas_of_continuousOn
        (f := fun x ↦ ∑ k : Fin 3, partial3 j (fun y ↦ curl3 u y k) x ^ 2)
        (continuousOn_finsetSum _ fun k _ ↦ (hc_curl_j k j).pow 2)
  rw [hL_eq, hR_eq]
  exact Finset.sum_congr rfl fun j _ ↦ hj_eq j

/-- Atomless finite-measure simplex identity:
`∫⁻ x, (ν (Iio x)) ^ k ∂ν = (ν univ) ^ (k + 1) / (k + 1)`
(proved by permutation symmetry on `Fin (k + 1) → ℝ`). -/
private lemma lintegral_Iio_pow_eq_div {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hatom : ∀ x : ℝ, ν {x} = 0) (k : ℕ) :
    (k + 1 : ℝ≥0∞) * ∫⁻ x : ℝ, (ν (Iio x)) ^ k ∂ν = (ν Set.univ) ^ (k + 1) := by
  let π : Measure (Fin (k + 1) → ℝ) := Measure.pi fun _ ↦ ν
  let S : Fin (k + 1) → Set (Fin (k + 1) → ℝ) := fun j ↦ {z | ∀ i ≠ j, z i < z j}
  have hSm : ∀ j : Fin (k + 1), MeasurableSet (S j) := fun j ↦ by
    have : S j = ⋂ i ∈ (Finset.univ.erase j), {z : Fin (k + 1) → ℝ | z i < z j} := by
      ext z; simp [S]
    rw [this]
    exact MeasurableSet.biInter (Finset.countable_toSet _) fun i _ ↦
      measurableSet_lt (measurable_pi_apply i) (measurable_pi_apply j)
  have hS_disj : Pairwise (Function.onFun Disjoint S) := fun j₁ j₂ hne ↦ by
    change Disjoint (S j₁) (S j₂)
    rw [Set.disjoint_left]; intro z hz₁ hz₂
    exact lt_asymm (hz₁ j₂ hne.symm) (hz₂ j₁ hne)
  have htie_zero : ∀ i j : Fin (k + 1), i ≠ j → π {z : Fin (k + 1) → ℝ | z i = z j} = 0 := by
    intro i j hne
    have hdiag : (ν.prod ν) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
      have hm : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
        measurableSet_eq_fun measurable_fst measurable_snd
      rw [Measure.prod_apply hm]
      refine (lintegral_congr fun x ↦ ?_).trans lintegral_zero
      change ν {y : ℝ | x = y} = 0
      simpa only [Set.ofPred_eq_eq_singleton'] using hatom x
    let e : (Fin (k + 1) → ℝ) ≃ᵐ ℝ × (Fin k → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) j
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ν) j
    have hj_ne : i ≠ j := hne
    let j' : Fin k := ⟨if i.val < j.val then i.val else i.val - 1, by
      have hi := i.isLt; have hj := j.isLt
      have hne_v : i.val ≠ j.val := fun he ↦ hj_ne (Fin.ext he)
      split_ifs <;> omega⟩
    have hj'_spec : j.succAbove j' = i := by
      ext
      have hne_v : i.val ≠ j.val := fun he ↦ hj_ne (Fin.ext he)
      by_cases hij : i.val < j.val
      · have hj'v : j'.val = i.val := by simp [j', hij]
        have hlt : j'.castSucc < j := by simp [Fin.lt_def, hj'v, hij]
        simp [Fin.succAbove, hlt, hj'v]
      · have hj'v : j'.val = i.val - 1 := by simp [j', hij]
        have hge : ¬(j'.castSucc < j) := by
          simp only [Fin.lt_def, Fin.val_castSucc, hj'v]; omega
        simp only [Fin.succAbove, hge, ↓reduceIte, Fin.val_succ, hj'v]; omega
    have heq_set : e ⁻¹' {p : ℝ × (Fin k → ℝ) | p.2 j' = p.1} =
        {z : Fin (k + 1) → ℝ | z i = z j} := by
      ext z
      change (j.removeNth z) j' = z j ↔ z i = z j
      simp [Fin.removeNth, hj'_spec]
    have hm_set : MeasurableSet {p : ℝ × (Fin k → ℝ) | p.2 j' = p.1} :=
      measurableSet_eq_fun (f := fun p : ℝ × (Fin k → ℝ) ↦ p.2 j') (g := Prod.fst)
        ((measurable_pi_apply j').comp measurable_snd) measurable_fst
    rw [← heq_set]
    change (Measure.pi fun _ : Fin (k + 1) ↦ ν) (e ⁻¹' {p : ℝ × (Fin k → ℝ) | p.2 j' = p.1}) = 0
    rw [hmp.measure_preimage hm_set.nullMeasurableSet, Measure.prod_apply hm_set]
    refine (lintegral_congr fun x ↦ ?_).trans lintegral_zero
    let e2 : (Fin k → ℝ) ≃ᵐ ℝ × (Fin (k - 1) → ℝ) := by
      cases k with
      | zero => exact (Fin.elim0 j')
      | succ k' => exact MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k' + 1) ↦ ℝ) j'
    cases k with
    | zero => exact Fin.elim0 j'
    | succ k' =>
      have hmp2 := measurePreserving_piFinSuccAbove (fun _ : Fin (k' + 1) ↦ ν) j'
      have hs2 : e2 ⁻¹' {q : ℝ × (Fin k' → ℝ) | q.1 = x} =
          {y : Fin (k' + 1) → ℝ | y j' = x} := by
        ext y; simp [e2, MeasurableEquiv.piFinSuccAbove]; rfl
      change (Measure.pi fun _ : Fin (k' + 1) ↦ ν) {y | y j' = x} = 0
      rw [← hs2, hmp2.measure_preimage
        (measurableSet_eq_fun measurable_fst measurable_const).nullMeasurableSet]
      rw [show {q : ℝ × (Fin k' → ℝ) | q.1 = x} = {x} ×ˢ Set.univ by ext q; simp]
      rw [Measure.prod_prod, hatom x, zero_mul]
  have hcov : π (⋃ j : Fin (k + 1), S j) = π Set.univ := by
    refine le_antisymm (measure_mono (Set.subset_univ _)) ?_
    have hsub : (⋃ j : Fin (k + 1), S j)ᶜ ⊆
        ⋃ i : Fin (k + 1), ⋃ j ∈ (Finset.univ.erase i),
          {z : Fin (k + 1) → ℝ | z i = z j} := by
      intro z hz
      simp only [Set.mem_compl_iff, Set.mem_iUnion, S, Set.mem_ofPred_eq, not_exists, not_forall,
        not_lt] at hz
      obtain ⟨j₀, hj₀⟩ :=
        Finset.exists_max_image (Finset.univ : Finset (Fin (k + 1))) z ⟨0, Finset.mem_univ _⟩
      obtain ⟨i, hi_ne, hle⟩ := hz j₀
      have heq : z i = z j₀ := le_antisymm (hj₀.2 i (Finset.mem_univ _)) hle
      exact Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨j₀, Set.mem_iUnion.mpr
        ⟨Finset.mem_erase.mpr ⟨hi_ne.symm, Finset.mem_univ _⟩, heq⟩⟩⟩
    have hnull : π (⋃ j : Fin (k + 1), S j)ᶜ = 0 := by
      refine measure_mono_null hsub ?_
      refine measure_iUnion_null fun i ↦ measure_iUnion_null fun j ↦ measure_iUnion_null fun hj ↦ ?_
      exact htie_zero i j (Finset.mem_erase.mp hj).1.symm
    have hadd := measure_add_measure_compl (μ := π) (MeasurableSet.iUnion hSm)
    rw [hnull, add_zero] at hadd
    exact hadd.symm.le
  have hSeq : ∀ j : Fin (k + 1), π (S j) = π (S 0) := fun j ↦ by
    let σ : Fin (k + 1) ≃ Fin (k + 1) := Equiv.swap j 0
    have hmp := measurePreserving_piCongrLeft (fun _ : Fin (k + 1) ↦ ν) σ
    let e := MeasurableEquiv.piCongrLeft (fun _ : Fin (k + 1) ↦ ℝ) σ
    have hpre : e ⁻¹' S 0 = S j := by
      ext z; simp only [Set.mem_preimage, S, Set.mem_ofPred_eq, e,
        MeasurableEquiv.coe_piCongrLeft]
      constructor
      · intro h i hi
        have h1 := h (σ i) (by
          intro heq
          have h2 : i = j := by
            have := congrArg σ.symm heq
            simpa [σ] using this
          exact hi h2)
        have hs0 : Equiv.piCongrLeft (fun _ ↦ ℝ) σ z 0 = z j := by
          simp [Equiv.piCongrLeft, σ]
        have hsi : Equiv.piCongrLeft (fun _ ↦ ℝ) σ z (σ i) = z i := by
          simp [Equiv.piCongrLeft]
        rwa [hsi, hs0] at h1
      · intro h i hi
        have hs0 : Equiv.piCongrLeft (fun _ ↦ ℝ) σ z 0 = z j := by
          simp [Equiv.piCongrLeft, σ]
        have hsi : Equiv.piCongrLeft (fun _ ↦ ℝ) σ z i = z (σ.symm i) := by
          simp [Equiv.piCongrLeft]
        rw [hsi, hs0]
        exact h (σ.symm i) (by
          intro heq
          have h2 : i = 0 := by
            have := congrArg σ heq
            simpa [σ] using this
          exact hi h2)
    rw [← hpre]
    exact hmp.measure_preimage (hSm 0).nullMeasurableSet
  have hS0 : π (S 0) = ∫⁻ x : ℝ, (ν (Iio x)) ^ k ∂ν := by
    let e : (Fin (k + 1) → ℝ) ≃ᵐ ℝ × (Fin k → ℝ) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) 0
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ν) 0
    let T : Set (ℝ × (Fin k → ℝ)) := {p | ∀ i : Fin k, p.2 i < p.1}
    have hTm : MeasurableSet T := by
      have : T = ⋂ i : Fin k, {p : ℝ × (Fin k → ℝ) | p.2 i < p.1} := by ext p; simp [T]
      rw [this]
      exact MeasurableSet.iInter fun i ↦
        measurableSet_lt ((measurable_pi_apply i).comp measurable_snd) measurable_fst
    have hpre : e ⁻¹' T = S 0 := by
      ext z; simp only [Set.mem_preimage, T, S, Set.mem_ofPred_eq]
      change (∀ i : Fin k, z (Fin.succ i) < z 0) ↔ ∀ i ≠ (0 : Fin (k + 1)), z i < z 0
      constructor
      · intro h i hi
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi
        exact h j
      · intro h j
        exact h j.succ (Fin.succ_ne_zero j)
    rw [← hpre]
    change (Measure.pi fun _ : Fin (k + 1) ↦ ν) (e ⁻¹' T) = _
    rw [hmp.measure_preimage hTm.nullMeasurableSet, Measure.prod_apply hTm]
    refine lintegral_congr fun x ↦ ?_
    change (Measure.pi fun _ : Fin k ↦ ν) {y | ∀ i : Fin k, y i < x} = (ν (Iio x)) ^ k
    rw [show {y : Fin k → ℝ | ∀ i : Fin k, y i < x} = Set.univ.pi (fun _ : Fin k ↦ Iio x) by
      ext y; simp]
    rw [Measure.pi_pi]
    simp
  have hsum : ∑ j : Fin (k + 1), π (S j) = π Set.univ := by
    have h := measure_iUnion (μ := π) hS_disj hSm
    rw [tsum_fintype, hcov] at h
    exact h.symm
  rw [show ∑ j : Fin (k + 1), π (S j) = (k + 1 : ℝ≥0∞) * π (S 0) by
    simp_rw [hSeq]; simp [Finset.sum_const, nsmul_eq_mul]] at hsum
  have huniv : π Set.univ = (ν Set.univ) ^ (k + 1) := by
    rw [show (Set.univ : Set (Fin (k + 1) → ℝ)) = Set.univ.pi (fun _ ↦ Set.univ) by ext; simp]
    rw [Measure.pi_pi]; simp
  rw [← hS0, hsum, huniv]

private lemma setIntegral_G_mul_I_pow_div {G : ℝ → ℝ} {t : ℝ} (_ht : 0 ≤ t)
    (hG_nn : ∀ s ∈ Ioc 0 t, 0 ≤ G s)
    (hG_int : IntegrableOn G (Ioc 0 t) volume) (k : ℕ) :
    ∫ s in Ioc 0 t, G s * ((∫ r in Ioc 0 s, G r) ^ k / (k.factorial : ℝ)) =
      (∫ r in Ioc 0 t, G r) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  let μ : Measure ℝ := volume.restrict (Ioc 0 t)
  let ν : Measure ℝ := μ.withDensity (fun s ↦ ENNReal.ofReal (G s))
  have hG_aem : AEMeasurable (fun s ↦ ENNReal.ofReal (G s)) μ :=
    hG_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hν_fin : IsFiniteMeasure ν := ⟨by
    change μ.withDensity (fun s ↦ ENNReal.ofReal (G s)) Set.univ < ∞
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hG_int
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs; exact hG_nn s hs)]
    exact ENNReal.ofReal_lt_top⟩
  have hν_atom : ∀ x : ℝ, ν {x} = 0 := fun x ↦ by
    change μ.withDensity (fun s ↦ ENNReal.ofReal (G s)) {x} = 0
    rw [withDensity_apply _ (measurableSet_singleton x)]
    have hμx : μ {x} = 0 := by
      rw [Measure.restrict_apply (measurableSet_singleton x)]
      exact measure_mono_null Set.inter_subset_left Real.volume_singleton
    rw [Measure.restrict_eq_zero.mpr hμx, lintegral_zero_measure]
  have hI_eq : ∀ s ∈ Ioc 0 t, ν (Iio s) = ENNReal.ofReal (∫ r in Ioc 0 s, G r) := fun s hs ↦ by
    change μ.withDensity (fun r ↦ ENNReal.ofReal (G r)) (Iio s) = _
    rw [withDensity_apply _ measurableSet_Iio]
    have hsub : μ.restrict (Iio s) = volume.restrict (Ioo 0 s) := by
      dsimp [μ]
      rw [Measure.restrict_restrict measurableSet_Iio]
      congr 1; ext r; simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Ioc, Set.mem_Ioo]
      constructor
      · intro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
      · intro ⟨h1, h2⟩; exact ⟨h2, h1, h2.le.trans hs.2⟩
    rw [hsub, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact (ofReal_integral_eq_lintegral_ofReal (hG_int.mono_set (Ioc_subset_Ioc_right hs.2))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          exact hG_nn r ⟨hr.1, hr.2.trans hs.2⟩)).symm
  have hν_univ : ν Set.univ = ENNReal.ofReal (∫ r in Ioc 0 t, G r) := by
    change μ.withDensity (fun r ↦ ENNReal.ofReal (G r)) Set.univ = _
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact (ofReal_integral_eq_lintegral_ofReal hG_int
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr; exact hG_nn r hr)).symm
  have hsym := lintegral_Iio_pow_eq_div hν_atom k
  rw [hν_univ] at hsym
  have hI_nn : ∀ s ∈ Ioc 0 t, 0 ≤ ∫ r in Ioc 0 s, G r := fun s hs ↦
    integral_nonneg_of_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact hG_nn r ⟨hr.1, hr.2.trans hs.2⟩)
  have hIt_nn : 0 ≤ ∫ r in Ioc 0 t, G r :=
    integral_nonneg_of_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr; exact hG_nn r hr)
  have hlhs : ∫⁻ s : ℝ, (ν (Iio s)) ^ k ∂ν =
      ENNReal.ofReal (∫ s in Ioc 0 t, G s * (∫ r in Ioc 0 s, G r) ^ k) := by
    have hm_pow : AEMeasurable (fun s ↦ (ν (Iio s)) ^ k) μ :=
      ((Monotone.measurable fun _ _ h ↦ measure_mono (Iio_subset_Iio h)).pow_const k).aemeasurable
    rw [lintegral_withDensity_eq_lintegral_mul₀ hG_aem hm_pow]
    have hcongr : ∫⁻ s, ((fun s ↦ ENNReal.ofReal (G s)) * fun s ↦ (ν (Iio s)) ^ k) s ∂μ =
        ∫⁻ s, ENNReal.ofReal (G s * (∫ r in Ioc 0 s, G r) ^ k) ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      dsimp only [Pi.mul_apply]
      rw [hI_eq s hs, ← ENNReal.ofReal_pow (hI_nn s hs), ← ENNReal.ofReal_mul (hG_nn s hs)]
    rw [hcongr]
    have hint_prod : Integrable (fun s ↦ G s * (∫ r in Ioc 0 s, G r) ^ k) μ := by
      refine (hG_int.mul_bdd (c := (∫ r in Ioc 0 t, G r) ^ k) ?_ ?_)
      · exact (((Monotone.measurable fun s₁ s₂ (hle : s₁ ≤ s₂) ↦
            measure_mono (Iio_subset_Iio hle) : Measurable (fun s ↦ ν (Iio s))).ennreal_toReal
              |>.pow_const k).aestronglyMeasurable.congr (by
                filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
                rw [hI_eq s hs, ENNReal.toReal_ofReal (hI_nn s hs)]))
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [Real.norm_of_nonneg (pow_nonneg (hI_nn s hs) k)]
        exact pow_le_pow_left₀ (hI_nn s hs)
          (setIntegral_mono_set hG_int
            (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr; exact hG_nn r hr)
            (Eventually.of_forall (Ioc_subset_Ioc_right hs.2))) k
    exact (ofReal_integral_eq_lintegral_ofReal hint_prod
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          exact mul_nonneg (hG_nn s hs) (pow_nonneg (hI_nn s hs) k))).symm
  rw [hlhs, ← ENNReal.ofReal_pow hIt_nn] at hsym
  have hreal : ((k + 1 : ℕ) : ℝ) * ∫ s in Ioc 0 t, G s * (∫ r in Ioc 0 s, G r) ^ k =
      (∫ r in Ioc 0 t, G r) ^ (k + 1) := by
    have hnn_int : 0 ≤ ∫ s in Ioc 0 t, G s * (∫ r in Ioc 0 s, G r) ^ k :=
      integral_nonneg_of_ae (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact mul_nonneg (hG_nn s hs) (pow_nonneg (hI_nn s hs) k))
    have := congrArg ENNReal.toReal hsym
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hnn_int,
      ENNReal.toReal_ofReal (pow_nonneg hIt_nn _)] at this
    rw [show ((k : ℝ≥0∞) + 1).toReal = ((k + 1 : ℕ) : ℝ) by
      rw [show (k : ℝ≥0∞) + 1 = ((k + 1 : ℕ) : ℝ≥0∞) by push_cast; rfl,
        ENNReal.toReal_natCast]] at this
    exact this
  have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := by positivity
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  rw [show (fun s ↦ G s * ((∫ r in Ioc 0 s, G r) ^ k / (k.factorial : ℝ))) =
      fun s ↦ (k.factorial : ℝ)⁻¹ * (G s * (∫ r in Ioc 0 s, G r) ^ k) by funext s; ring,
    integral_const_mul, Nat.factorial_succ, Nat.cast_mul]
  field_simp [hfac_pos.ne', hk1_pos.ne']
  linarith [hreal]

/-- **Integral Grönwall Inequality for Merely `L¹` Coefficients** (NO `ContinuousOn`, NO
`HasDerivAt`!): if `G ≥ 0` is `IntegrableOn (Ioc 0 T)`, `E` is measurable, `0 ≤ E ≤ M`, and
`E t ≤ A + ∫ s in Ioc 0 t, G s * E s` for all `t ∈ [0, T]`, then
**`E t ≤ A * exp(∫ s in Ioc 0 t, G s)`** for all `t ∈ [0, T]`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Appendix B.2 (Integral Grönwall inequality for L^1 coefficients)"
  (relation := adapted)]
theorem integral_gronwall_l1 {E G : ℝ → ℝ} {A M T : ℝ}
    (_hT : 0 ≤ T) (hA : 0 ≤ A) (_hM : 0 ≤ M) (hAM : A ≤ M)
    (hG_nn : ∀ s ∈ Ioc 0 T, 0 ≤ G s)
    (hG_int : IntegrableOn G (Ioc 0 T) volume)
    (hE_meas : AEStronglyMeasurable E (volume.restrict (Ioc 0 T)))
    (hE_nn : ∀ s ∈ Ioc 0 T, 0 ≤ E s)
    (hE_bd : ∀ s ∈ Ioc 0 T, E s ≤ M)
    (hineq : ∀ t ∈ Icc 0 T, E t ≤ A + ∫ s in Ioc 0 t, G s * E s) :
    ∀ t ∈ Icc 0 T, E t ≤ A * Real.exp (∫ s in Ioc 0 t, G s) := by
  let I : ℝ → ℝ := fun s ↦ ∫ r in Ioc 0 s, G r
  have hI_nn : ∀ s ∈ Icc 0 T, 0 ≤ I s := fun s hs ↦
    integral_nonneg_of_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact hG_nn r ⟨hr.1, hr.2.trans hs.2⟩)
  have hI_int : ∀ s ∈ Icc 0 T, IntegrableOn (fun r ↦ G r * E r) (Ioc 0 s) volume :=
    fun s hs ↦ (hG_int.mono_set (Ioc_subset_Ioc_right hs.2)).mul_bdd
      (hE_meas.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right hs.2) le_rfl))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          rw [Real.norm_of_nonneg (hE_nn r ⟨hr.1, hr.2.trans hs.2⟩)]
          exact hE_bd r ⟨hr.1, hr.2.trans hs.2⟩)
  have hI_aem : ∀ s ∈ Icc 0 T, AEStronglyMeasurable I (volume.restrict (Ioc 0 s)) := fun s hs ↦ by
    have hmono : MonotoneOn I (Icc 0 T) := fun r₁ hr₁ r₂ hr₂ hle ↦
      setIntegral_mono_set (hG_int.mono_set (Ioc_subset_Ioc_right hr₂.2))
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
            exact hG_nn r ⟨hr.1, hr.2.trans hr₂.2⟩)
        (Eventually.of_forall (Ioc_subset_Ioc_right hle))
    have hmono_I : Monotone (fun r ↦ I (max 0 (min r T))) := fun r₁ r₂ hle ↦
      hmono ⟨le_max_left _ _, max_le _hT (min_le_right _ _)⟩
        ⟨le_max_left _ _, max_le _hT (min_le_right _ _)⟩
        (max_le_max_left 0 (min_le_min_right T hle))
    refine hmono_I.measurable.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    simp [min_eq_left (hr.2.trans hs.2), max_eq_right hr.1.le]
  have hI_pow_int : ∀ (k : ℕ) {s : ℝ}, s ∈ Icc 0 T →
      IntegrableOn (fun r ↦ G r * (I r ^ k / (k.factorial : ℝ))) (Ioc 0 s) volume :=
    fun k s hs ↦ (hG_int.mono_set (Ioc_subset_Ioc_right hs.2)).mul_bdd
      (((hI_aem s hs).pow k).mul_const (k.factorial : ℝ)⁻¹ |>.congr (Eventually.of_forall fun _ ↦
        (div_eq_mul_inv _ _).symm))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
          have hrI := hI_nn r ⟨hr.1.le, hr.2.trans hs.2⟩
          have hr_le : I r ≤ I s :=
            setIntegral_mono_set (hG_int.mono_set (Ioc_subset_Ioc_right hs.2))
              (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
                  exact hG_nn u ⟨hu.1, hu.2.trans hs.2⟩)
              (Eventually.of_forall (Ioc_subset_Ioc_right hr.2))
          rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg hrI k) (by positivity))]
          exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hrI hr_le k) (by positivity))
  have hiter : ∀ n : ℕ, ∀ t ∈ Icc 0 T,
      E t ≤ A * (∑ k ∈ Finset.range n, I t ^ k / (k.factorial : ℝ)) +
        M * (I t ^ n / (n.factorial : ℝ)) := by
    intro n; induction n with
    | zero =>
      intro t ht
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, zero_add, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
      by_cases ht0 : t = 0
      · subst ht0
        have := hineq 0 ⟨le_rfl, _hT⟩
        simp at this
        exact this.trans hAM
      · exact hE_bd t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), ht.2⟩
    | succ n ih =>
      intro t ht
      have h1 := hineq t ht
      have hrhs_int : IntegrableOn (fun s ↦ G s *
          (A * (∑ k ∈ Finset.range n, I s ^ k / (k.factorial : ℝ)) +
           M * (I s ^ n / (n.factorial : ℝ)))) (Ioc 0 t) volume := by
        have hsum_i : IntegrableOn (fun s ↦ ∑ k ∈ Finset.range n,
            G s * (I s ^ k / (k.factorial : ℝ))) (Ioc 0 t) volume :=
          integrable_finsetSum _ fun k _ ↦ hI_pow_int k ht
        have heq : (fun s ↦ G s *
            (A * (∑ k ∈ Finset.range n, I s ^ k / (k.factorial : ℝ)) +
             M * (I s ^ n / (n.factorial : ℝ)))) = fun s ↦
            A * (∑ k ∈ Finset.range n, G s * (I s ^ k / (k.factorial : ℝ))) +
            M * (G s * (I s ^ n / (n.factorial : ℝ))) := by
          funext s; rw [mul_add, ← mul_assoc, mul_comm (G s) A, mul_assoc, Finset.mul_sum]; ring
        rw [heq]
        exact (hsum_i.const_mul A).add ((hI_pow_int n ht).const_mul M)
      have hmono := integral_mono_ae (hI_int t ht) hrhs_int (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact mul_le_mul_of_nonneg_left (ih s ⟨hs.1.le, hs.2.trans ht.2⟩)
          (hG_nn s ⟨hs.1, hs.2.trans ht.2⟩))
      have heval : ∫ s in Ioc 0 t, G s *
            (A * (∑ k ∈ Finset.range n, I s ^ k / (k.factorial : ℝ)) +
             M * (I s ^ n / (n.factorial : ℝ))) =
          A * (∑ k ∈ Finset.range n, I t ^ (k + 1) / ((k + 1).factorial : ℝ)) +
          M * (I t ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
        have heq : (fun s ↦ G s *
            (A * (∑ k ∈ Finset.range n, I s ^ k / (k.factorial : ℝ)) +
             M * (I s ^ n / (n.factorial : ℝ)))) = fun s ↦
            A * (∑ k ∈ Finset.range n, G s * (I s ^ k / (k.factorial : ℝ))) +
            M * (G s * (I s ^ n / (n.factorial : ℝ))) := by
          funext s; rw [mul_add, ← mul_assoc, mul_comm (G s) A, mul_assoc, Finset.mul_sum]; ring
        rw [heq, integral_add
            ((integrable_finsetSum _ fun k _ ↦ hI_pow_int k ht).const_mul A)
            ((hI_pow_int n ht).const_mul M),
          integral_const_mul, integral_const_mul,
          integral_finsetSum _ fun k _ ↦ hI_pow_int k ht]
        congr 2
        · refine Finset.sum_congr rfl fun k _ ↦ ?_
          exact setIntegral_G_mul_I_pow_div ht.1
            (fun r hr ↦ hG_nn r ⟨hr.1, hr.2.trans ht.2⟩)
            (hG_int.mono_set (Ioc_subset_Ioc_right ht.2)) k
        · exact setIntegral_G_mul_I_pow_div ht.1
            (fun r hr ↦ hG_nn r ⟨hr.1, hr.2.trans ht.2⟩)
            (hG_int.mono_set (Ioc_subset_Ioc_right ht.2)) n
      rw [heval] at hmono
      have hshift : ∑ k ∈ Finset.range (n + 1), I t ^ k / (k.factorial : ℝ) =
          1 + ∑ k ∈ Finset.range n, I t ^ (k + 1) / ((k + 1).factorial : ℝ) := by
        rw [Finset.sum_range_succ']; simp [add_comm]
      rw [hshift, mul_add, mul_one]
      linarith [h1, hmono]
  intro t ht
  have hsum_le : ∀ n : ℕ, ∑ k ∈ Finset.range n, I t ^ k / (k.factorial : ℝ) ≤ Real.exp (I t) :=
    fun n ↦ by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      exact Summable.sum_le_tsum (Finset.range n) (fun k _ ↦ by
        exact div_nonneg (pow_nonneg (hI_nn t ht) k) (by positivity))
        (Real.summable_pow_div_factorial (I t))
  have hbound_n : ∀ n : ℕ, E t ≤ A * Real.exp (I t) + M * (I t ^ n / (n.factorial : ℝ)) :=
    fun n ↦ (hiter n t ht).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left (hsum_le n) hA) _)
  have hlim : Tendsto (fun n : ℕ ↦ A * Real.exp (I t) + M * (I t ^ n / (n.factorial : ℝ)))
      atTop (𝓝 (A * Real.exp (I t))) := by
    have h0 := (Real.summable_pow_div_factorial (I t)).tendsto_atTop_zero
    simpa [mul_zero, add_zero] using tendsto_const_nhds.add (h0.const_mul M)
  exact ge_of_tendsto hlim (Eventually.of_forall hbound_n)

/-- **Integral Grönwall Inequality with Dissipation for `L¹` Coefficients**:
if `E t + c * ∫ s in Ioc 0 t, D s ≤ A + ∫ s in Ioc 0 t, G s * E s` with `G ∈ L¹(0, T)`, `G ≥ 0`,
`c ≥ 0`, `D ≥ 0`, then **`E t + c * ∫ s in Ioc 0 t, D s ≤ A * exp(∫ s in Ioc 0 t, G s)`**!
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Appendix B.2 (Integral Grönwall inequality with dissipation)"
  (relation := adapted)]
theorem integral_gronwall_dissipation_l1 {E D G : ℝ → ℝ} {A M c T : ℝ}
    (hT : 0 ≤ T) (hA : 0 ≤ A) (hM : 0 ≤ M) (hc : 0 ≤ c) (hAM : A ≤ M)
    (hG_nn : ∀ s ∈ Ioc 0 T, 0 ≤ G s)
    (hG_int : IntegrableOn G (Ioc 0 T) volume)
    (hD_nn : ∀ s ∈ Ioc 0 T, 0 ≤ D s)
    (hE_meas : AEStronglyMeasurable E (volume.restrict (Ioc 0 T)))
    (hE_nn : ∀ s ∈ Ioc 0 T, 0 ≤ E s)
    (hE_bd : ∀ s ∈ Ioc 0 T, E s ≤ M)
    (hineq : ∀ t ∈ Icc 0 T,
      E t + c * ∫ s in Ioc 0 t, D s ≤ A + ∫ s in Ioc 0 t, G s * E s) :
    ∀ t ∈ Icc 0 T,
      E t + c * ∫ s in Ioc 0 t, D s ≤ A * Real.exp (∫ s in Ioc 0 t, G s) := by
  have hE_only : ∀ t ∈ Icc 0 T, E t ≤ A + ∫ s in Ioc 0 t, G s * E s := fun t ht ↦ by
    have hd_nn : 0 ≤ ∫ s in Ioc 0 t, D s :=
      integral_nonneg_of_ae (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact hD_nn s ⟨hs.1, hs.2.trans ht.2⟩)
    linarith [hineq t ht, mul_nonneg hc hd_nn]
  let E' : ℝ → ℝ := fun s ↦ if s = 0 then min (E 0) A else E s
  have hE'_eq : ∀ s ∈ Ioc 0 T, E' s = E s := fun s hs ↦ ite_eq_right hs.1.ne'
  have hE'_gron : ∀ t ∈ Icc 0 T, E' t ≤ A * Real.exp (∫ s in Ioc 0 t, G s) := by
    have hE0_le : E 0 ≤ A := by
      have := hE_only 0 ⟨le_rfl, hT⟩; simpa using this
    exact integral_gronwall_l1 (E := E') hT hA hM hAM hG_nn hG_int
      (hE_meas.congr (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact (hE'_eq s hs).symm))
      (fun s hs ↦ by rw [hE'_eq s hs]; exact hE_nn s hs)
      (fun s hs ↦ by rw [hE'_eq s hs]; exact hE_bd s hs)
      (fun t ht ↦ by
        have hcongr : ∫ s in Ioc 0 t, G s * E' s = ∫ s in Ioc 0 t, G s * E s :=
          integral_congr_ae (by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            rw [hE'_eq s ⟨hs.1, hs.2.trans ht.2⟩])
        rw [hcongr]
        by_cases ht0 : t = 0
        · subst ht0; simp [E', hE0_le]
        · simpa [E', ht0] using hE_only t ht)
  intro t ht
  let I : ℝ → ℝ := fun s ↦ ∫ r in Ioc 0 s, G r
  have hI_nn : ∀ s ∈ Icc 0 T, 0 ≤ I s := fun s hs ↦
    integral_nonneg_of_ae (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      exact hG_nn r ⟨hr.1, hr.2.trans hs.2⟩)
  have hI_aem : AEStronglyMeasurable I (volume.restrict (Ioc 0 t)) := by
    have hmono : MonotoneOn I (Icc 0 T) := fun r₁ hr₁ r₂ hr₂ hle ↦
      setIntegral_mono_set (hG_int.mono_set (Ioc_subset_Ioc_right hr₂.2))
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
            exact hG_nn r ⟨hr.1, hr.2.trans hr₂.2⟩)
        (Eventually.of_forall (Ioc_subset_Ioc_right hle))
    have hmono_I : Monotone (fun r ↦ I (max 0 (min r T))) := fun r₁ r₂ hle ↦
      hmono ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
        ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
        (max_le_max_left 0 (min_le_min_right T hle))
    refine hmono_I.measurable.aestronglyMeasurable.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    simp [min_eq_left (hr.2.trans ht.2), max_eq_right hr.1.le]
  have hexp_eq : ∫ s in Ioc 0 t, G s * Real.exp (I s) = Real.exp (I t) - 1 := by
    have hG_aem : AEMeasurable (fun s ↦ ENNReal.ofReal (G s)) (volume.restrict (Ioc 0 t)) :=
      (hG_int.mono_set (Ioc_subset_Ioc_right ht.2)).aestronglyMeasurable.aemeasurable.ennreal_ofReal
    have hl : ∫⁻ s in Ioc 0 t, ENNReal.ofReal (G s * Real.exp (I s)) =
        ENNReal.ofReal (Real.exp (I t) - 1) := by
      have htsum : ∀ s ∈ Ioc 0 t, ENNReal.ofReal (G s * Real.exp (I s)) =
          ∑' k : ℕ, ENNReal.ofReal (G s * (I s ^ k / (k.factorial : ℝ))) := fun s hs ↦ by
        have hsum : HasSum (fun k : ℕ ↦ I s ^ k / (k.factorial : ℝ)) (Real.exp (I s)) := by
          rw [Real.exp_eq_exp_ℝ]
          exact NormedSpace.expSeries_div_hasSum_exp (I s)
        have hmul := hsum.mul_left (G s)
        rw [← ENNReal.ofReal_tsum_of_nonneg
          (fun k ↦ mul_nonneg (hG_nn s ⟨hs.1, hs.2.trans ht.2⟩)
            (div_nonneg (pow_nonneg (hI_nn s ⟨hs.1.le, hs.2.trans ht.2⟩) k) (by positivity)))
          hmul.summable, hmul.tsum_eq]
      rw [lintegral_congr_ae (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs; exact htsum s hs),
        lintegral_tsum (f := fun k s ↦ ENNReal.ofReal (G s * (I s ^ k / (k.factorial : ℝ))))
          (fun k ↦ (hG_aem.mul
            (((hI_aem.pow k).mul_const (k.factorial : ℝ)⁻¹).aemeasurable.ennreal_ofReal)).congr
            (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
                rw [Pi.mul_apply, ENNReal.ofReal_mul (hG_nn s ⟨hs.1, hs.2.trans ht.2⟩),
                  div_eq_mul_inv, Pi.pow_apply]))]
      have hterm : ∀ k : ℕ,
          ∫⁻ s in Ioc 0 t, ENNReal.ofReal (G s * (I s ^ k / (k.factorial : ℝ))) =
            ENNReal.ofReal (I t ^ (k + 1) / ((k + 1).factorial : ℝ)) := fun k ↦ by
        have hi : IntegrableOn (fun s ↦ G s * (I s ^ k / (k.factorial : ℝ))) (Ioc 0 t) volume :=
          (hG_int.mono_set (Ioc_subset_Ioc_right ht.2)).mul_bdd
            (((hI_aem.pow k).mul_const (k.factorial : ℝ)⁻¹).congr
              (Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm))
            (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
                have hsI := hI_nn s ⟨hs.1.le, hs.2.trans ht.2⟩
                have hs_le : I s ≤ I t :=
                  setIntegral_mono_set (hG_int.mono_set (Ioc_subset_Ioc_right ht.2))
                    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
                        exact hG_nn u ⟨hu.1, hu.2.trans ht.2⟩)
                    (Eventually.of_forall (Ioc_subset_Ioc_right hs.2))
                rw [Real.norm_of_nonneg (div_nonneg (pow_nonneg hsI k) (by positivity))]
                exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hsI hs_le k) (by positivity))
        rw [← ofReal_integral_eq_lintegral_ofReal hi
            (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
                exact mul_nonneg (hG_nn s ⟨hs.1, hs.2.trans ht.2⟩)
                  (div_nonneg (pow_nonneg (hI_nn s ⟨hs.1.le, hs.2.trans ht.2⟩) k)
                    (by positivity))),
          setIntegral_G_mul_I_pow_div ht.1 (fun r hr ↦ hG_nn r ⟨hr.1, hr.2.trans ht.2⟩)
            (hG_int.mono_set (Ioc_subset_Ioc_right ht.2)) k]
      simp_rw [hterm]
      have hsum_exp : HasSum (fun k : ℕ ↦ I t ^ (k + 1) / ((k + 1).factorial : ℝ))
          (Real.exp (I t) - 1) := by
        have h := NormedSpace.expSeries_div_hasSum_exp (I t)
        rw [← Real.exp_eq_exp_ℝ] at h
        have hsh := (hasSum_nat_add_iff' 1).mpr h
        simpa [Finset.sum_range_one] using hsh
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun k ↦ div_nonneg (pow_nonneg (hI_nn t ht) (k + 1)) (by positivity))
        hsum_exp.summable, hsum_exp.tsum_eq]
    have hi_exp : IntegrableOn (fun s ↦ G s * Real.exp (I s)) (Ioc 0 t) volume :=
      (hG_int.mono_set (Ioc_subset_Ioc_right ht.2)).mul_bdd
        (Real.continuous_exp.comp_aestronglyMeasurable hI_aem)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            rw [Real.norm_of_nonneg (Real.exp_pos _).le]
            exact Real.exp_le_exp.mpr (setIntegral_mono_set
              (hG_int.mono_set (Ioc_subset_Ioc_right ht.2))
              (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
                  exact hG_nn u ⟨hu.1, hu.2.trans ht.2⟩)
              (Eventually.of_forall (Ioc_subset_Ioc_right hs.2))))
    rw [← ofReal_integral_eq_lintegral_ofReal hi_exp
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          exact mul_nonneg (hG_nn s ⟨hs.1, hs.2.trans ht.2⟩) (Real.exp_pos _).le)] at hl
    have := congrArg ENNReal.toReal hl
    rwa [ENNReal.toReal_ofReal (integral_nonneg_of_ae (by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          exact mul_nonneg (hG_nn s ⟨hs.1, hs.2.trans ht.2⟩) (Real.exp_pos _).le)),
      ENNReal.toReal_ofReal (sub_nonneg.mpr (Real.one_le_exp (hI_nn t ht)))] at this
  have hGE_int : IntegrableOn (fun s ↦ G s * E s) (Ioc 0 t) volume :=
    (hG_int.mono_set (Ioc_subset_Ioc_right ht.2)).mul_bdd
      (hE_meas.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          rw [Real.norm_of_nonneg (hE_nn s ⟨hs.1, hs.2.trans ht.2⟩)]
          exact hE_bd s ⟨hs.1, hs.2.trans ht.2⟩)
  have hGrhs_int : IntegrableOn (fun s ↦ A * (G s * Real.exp (I s))) (Ioc 0 t) volume :=
    ((hG_int.mono_set (Ioc_subset_Ioc_right ht.2)).mul_bdd
      (Real.continuous_exp.comp_aestronglyMeasurable hI_aem)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_exp.mpr (setIntegral_mono_set
            (hG_int.mono_set (Ioc_subset_Ioc_right ht.2))
            (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
                exact hG_nn u ⟨hu.1, hu.2.trans ht.2⟩)
            (Eventually.of_forall (Ioc_subset_Ioc_right hs.2))))).const_mul A
  have hstep : ∫ s in Ioc 0 t, G s * E s ≤ A * (Real.exp (I t) - 1) := by
    calc ∫ s in Ioc 0 t, G s * E s
        ≤ ∫ s in Ioc 0 t, A * (G s * Real.exp (I s)) :=
          integral_mono_ae hGE_int hGrhs_int (by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            have h := hE'_gron s ⟨hs.1.le, hs.2.trans ht.2⟩
            rw [hE'_eq s ⟨hs.1, hs.2.trans ht.2⟩] at h
            have := mul_le_mul_of_nonneg_left h (hG_nn s ⟨hs.1, hs.2.trans ht.2⟩)
            linarith)
      _ = A * ∫ s in Ioc 0 t, G s * Real.exp (I s) := integral_const_mul A _
      _ = A * (Real.exp (I t) - 1) := by rw [hexp_eq]
  linarith [hineq t ht, hstep]

/-! #### 6B: Periodic `W^{1,2}(𝕋³)`, Mollification `L^q` Contraction & Weak Sobolev `H¹ ↪ L⁶` -/

/-- Genuine `L`-periodicity of a scalar field extended to all of `ℝ³`:
shifting any single coordinate by `L` leaves `f` unchanged. -/
def IsPeriodicExt3 (L : ℝ) (f : Vec3 → ℝ) : Prop :=
  ∀ x : Vec3, ∀ i : Fin 3, f (Function.update x i (x i + L)) = f x

/-- Weak partial derivative `∂_i u = g` in the sense of distributions on `ℝ³`
(for `L`-periodic locally integrable functions `u, g`, this is equivalent to testing against all
`C¹` `L`-periodic test functions on `𝕋³`). -/
def HasPeriodicWeakPartial3 (_L : ℝ) (u g : Vec3 → ℝ) (i : Fin 3) : Prop :=
  ∀ φ : Vec3 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
    ∫ x : Vec3, u x * partial3 i φ x = -∫ x : Vec3, g x * φ x

/-- Membership in the periodic Sobolev space `W^{1,2}(𝕋³)` with weak gradient `g`. -/
def MemPeriodicW12 (L : ℝ) (u : Vec3 → ℝ) (g : Fin 3 → Vec3 → ℝ) : Prop :=
  IsPeriodicExt3 L u ∧
  (∀ i : Fin 3, IsPeriodicExt3 L (g i)) ∧
  MemLp (fun p ↦ u (toVec3 p)) 2 (torusMeas L) ∧
  (∀ i : Fin 3, MemLp (fun p ↦ g i (toVec3 p)) 2 (torusMeas L)) ∧
  (∀ i : Fin 3, HasPeriodicWeakPartial3 L u (g i) i)

/-- Membership in the periodic vector Sobolev space `W^{1,2}(𝕋³; ℝ³)` with weak gradient `du`,
where `du k i` is the weak partial derivative `∂_i u_k`. -/
def MemPeriodicW12Vec (L : ℝ) (u : Vec3 → Vec3) (du : Fin 3 → Fin 3 → Vec3 → ℝ) : Prop :=
  ∀ k : Fin 3, MemPeriodicW12 L (fun x ↦ u x k) (du k)

/-- Every constant function on `ℝ³` has zero periodic weak partial derivative in every direction
(proved via `piFinSuccAbove` Fubini and 1D FTC on `[-(R'+1), R'+1]`). -/
lemma hasPeriodicWeakPartial3_const (L c : ℝ) (i : Fin 3) :
    HasPeriodicWeakPartial3 L (fun _ ↦ c) (fun _ ↦ 0) i := by
  intro φ hφ hcs
  simp only [zero_mul, integral_zero, neg_zero]
  have hzero_int : ∫ y : Vec3, partial3 i φ y = 0 := by
    obtain ⟨R, hR_sub⟩ := hcs.isCompact.isBounded.subset_ball (0 : Vec3)
    set R' : ℝ := max R 1 + 1
    have hR'_pos : 0 < R' := by linarith [le_max_right R 1]
    have hsupp_zero : ∀ y : Vec3, max R 1 ≤ |y i| → φ y = 0 := fun y hy ↦ by
      by_contra hne
      have hmem : y ∈ Metric.ball (0 : Vec3) R := hR_sub (subset_tsupport φ hne)
      rw [Metric.mem_ball, dist_zero_right] at hmem
      have hle : |y i| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm y i
      linarith [le_max_left R 1]
    have hpd_zero : ∀ y : Vec3, max R 1 < |y i| → partial3 i φ y = 0 := fun y hy ↦ by
      have hloc : φ =ᶠ[𝓝 y] 0 := by
        have ho : IsOpen {z : Vec3 | max R 1 < |z i|} :=
          isOpen_lt continuous_const (continuous_abs.comp (continuous_apply i))
        filter_upwards [ho.mem_nhds hy] with z hz
        exact hsupp_zero z hz.le
      unfold partial3
      rw [hloc.fderiv_eq]; simp
    have hfp : Continuous (partial3 i φ) := by
      change Continuous (fun y ↦ fderiv ℝ φ y (Pi.single i 1))
      exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).continuous.comp
        (hφ.continuous_fderiv (by decide))
    have h1d : ∀ g : Fin 2 → ℝ, ∫ s : ℝ, partial3 i φ (i.insertNth s g) = 0 := fun g ↦ by
      have hcont : Continuous (fun s : ℝ ↦ partial3 i φ (i.insertNth s g)) :=
        hfp.comp (continuous_pi fun j ↦ by
          by_cases hj : j = i
          · subst hj; simp only [Fin.insertNth_apply_same]; exact continuous_id
          · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
            simp only [Fin.insertNth_apply_succAbove]; exact continuous_const)
      have hsupp1 : Function.support (fun s : ℝ ↦ partial3 i φ (i.insertNth s g)) ⊆
          Ioc (-R') R' := fun s hs ↦ by
        by_contra hnot
        apply hs
        have hgt : max R 1 < |s| := by
          rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hnot
          rcases hnot with h1 | h2
          · rw [abs_of_neg (by linarith [le_max_right R 1])]; dsimp [R'] at h1; linarith
          · rw [abs_of_pos (by linarith [le_max_right R 1])]; dsimp [R'] at h2; linarith
        exact hpd_zero (i.insertNth s g) (by simpa [Fin.insertNth_apply_same] using hgt)
      have heq_int : ∫ s : ℝ, partial3 i φ (i.insertNth s g) =
          ∫ s in (-R')..R', partial3 i φ (i.insertNth s g) := by
        rw [intervalIntegral.integral_of_le (by linarith)]
        symm
        exact setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ by
          by_contra hne; exact hs (hsupp1 hne)
      rw [heq_int]
      have hderiv : ∀ s ∈ uIcc (-R') R',
          HasDerivAt (fun r : ℝ ↦ φ (i.insertNth r g)) (partial3 i φ (i.insertNth s g)) s := by
        intro s _
        have hins : HasFDerivAt (fun r : ℝ ↦ (i.insertNth r g : Vec3))
            ((ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single i (1 : ℝ) : Vec3)) s := by
          refine hasFDerivAt_pi'' fun j ↦ ?_
          by_cases hj : j = i
          · subst hj
            have he : ((ContinuousLinearMap.proj j).comp
                ((ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single j (1 : ℝ) : Vec3))) =
                ContinuousLinearMap.id ℝ ℝ := by ext; simp
            rw [he]; simp only [Fin.insertNth_apply_same]
            convert hasFDerivAt_id s using 1; rfl
          · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
            have he : ((ContinuousLinearMap.proj (i.succAbove j')).comp
                ((ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single i (1 : ℝ) : Vec3))) = 0 := by
              ext; simp
            rw [he]; simpa [Fin.insertNth_apply_succAbove] using hasFDerivAt_const (g j') s
        have hc := ((hφ.differentiable (by decide) (i.insertNth s g)).hasFDerivAt.comp s hins)
        have heq_d :
            ((fderiv ℝ φ (i.insertNth s g)).comp
              ((ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single i (1 : ℝ) : Vec3))) 1 =
            partial3 i φ (i.insertNth s g) := by
          simp [partial3]
        have hd : HasDerivAt (fun r : ℝ ↦ φ (i.insertNth r g))
            (((fderiv ℝ φ (i.insertNth s g)).comp
              ((ContinuousLinearMap.id ℝ ℝ).smulRight (Pi.single i (1 : ℝ) : Vec3))) 1) s :=
          hc.hasDerivAt
        rwa [heq_d] at hd
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (hcont.intervalIntegrable (-R') R')]
      have hR1 : max R 1 ≤ |R'| := by rw [abs_of_pos hR'_pos]; dsimp [R']; linarith
      have hR2 : max R 1 ≤ |-R'| := by rw [abs_neg, abs_of_pos hR'_pos]; dsimp [R']; linarith
      rw [hsupp_zero (i.insertNth R' g) (by simpa [Fin.insertNth_apply_same] using hR1),
        hsupp_zero (i.insertNth (-R') g) (by simpa [Fin.insertNth_apply_same] using hR2),
        sub_self]
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) i
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin 3 ↦ (volume : Measure ℝ)) i).symm e
    have hcs_pd : HasCompactSupport (partial3 i φ) :=
      IsCompact.of_isClosed_subset hcs.isCompact isClosed_closure <|
        closure_minimal (fun y hy ↦ by
          by_contra hnot
          apply hy
          have hloc : φ =ᶠ[𝓝 y] 0 := by
            filter_upwards [(isOpen_compl_iff.mpr isClosed_closure).mem_nhds hnot] with z hz
            by_contra hnz; exact hz (subset_tsupport φ hnz)
          unfold partial3; rw [hloc.fderiv_eq]; simp) isClosed_closure
    have hint_pd : Integrable (partial3 i φ) volume :=
      hfp.integrable_of_hasCompactSupport hcs_pd
    have heq_fub : ∫ y : Vec3, partial3 i φ y =
        ∫ p : ℝ × (Fin 2 → ℝ), partial3 i φ (i.insertNth p.1 p.2)
          ∂(volume.prod (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ))) := by
      have h := hmp.integral_comp' (partial3 i φ)
      exact h.symm
    have hint_p : Integrable (fun p : ℝ × (Fin 2 → ℝ) ↦ partial3 i φ (i.insertNth p.1 p.2))
        (volume.prod (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ))) :=
      (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr hint_pd
    rw [heq_fub, integral_prod_symm _ hint_p]
    simp_rw [h1d]; simp only [integral_zero]
  rw [integral_const_mul, hzero_int, mul_zero]

lemma isPeriodicExt3_sub_shift {L : ℝ} {f : Vec3 → ℝ} (hper : IsPeriodicExt3 L f)
    (x : Vec3) (i : Fin 3) (n : ℤ) :
    f (Function.update x i (x i + (n : ℝ) * L)) = f x := by
  induction n using Int.induction_on with
  | zero => simp [Function.update_eq_self]
  | succ k ih =>
    have := hper (Function.update x i (x i + (k : ℝ) * L)) i
    simp only [Function.update_idem, Function.update_self] at this
    push_cast; rw [show x i + ((k : ℝ) + 1) * L = x i + (k : ℝ) * L + L by ring]
    exact this.trans ih
  | pred k ih =>
    have := hper (Function.update x i (x i + (-(k : ℝ) - 1) * L)) i
    simp only [Function.update_idem, Function.update_self] at this
    rw [show x i + (-(k : ℝ) - 1) * L + L = x i + (-(k : ℝ)) * L by ring] at this
    have hcast : (((-(k : ℤ) - 1 : ℤ) : ℝ)) = -(k : ℝ) - 1 := by push_cast; ring
    have hcast' : (((-(k : ℤ) : ℤ) : ℝ)) = -(k : ℝ) := by push_cast; ring
    rw [hcast, ← this, ← hcast']; exact ih

/-- 1D periodic translation invariance of `∫⁻ s in Ioc 0 L, h (s - a)`. -/
private lemma lintegral_Ioc_periodic_sub {L a : ℝ} (hL : 0 < L) {h : ℝ → ℝ≥0∞}
    (hper : ∀ s : ℝ, h (s + L) = h s) :
    ∫⁻ s in Ioc 0 L, h (s - a) = ∫⁻ s in Ioc 0 L, h s := by
  have hshift_z : ∀ (s : ℝ) (n : ℤ), h (s + (n : ℝ) * L) = h s := fun s n ↦ by
    induction n using Int.induction_on with
    | zero => simp
    | succ k ih =>
      rw [show (((k : ℤ) + 1 : ℤ) : ℝ) = (k : ℝ) + 1 by push_cast; rfl,
        show s + ((k : ℝ) + 1) * L = (s + (k : ℝ) * L) + L by ring, hper]
      simpa using ih
    | pred k ih =>
      have h1 := hper (s + (-(k : ℝ) - 1) * L)
      rw [show s + (-(k : ℝ) - 1) * L + L = s + (-(k : ℝ)) * L by ring] at h1
      rw [show ((-(k : ℤ) - 1 : ℤ) : ℝ) = -(k : ℝ) - 1 by push_cast; rfl, ← h1]
      simpa using ih
  let r : ℝ := a - (⌊a / L⌋ : ℝ) * L
  have hr0 : 0 ≤ r := by
    have := Int.floor_le (a / L)
    dsimp [r]; nlinarith [mul_le_mul_of_nonneg_right this hL.le, div_mul_cancel₀ a hL.ne']
  have hrL : r < L := by
    have := Int.lt_floor_add_one (a / L)
    dsimp [r]; nlinarith [mul_lt_mul_of_pos_right this hL, div_mul_cancel₀ a hL.ne']
  have hred : ∀ s : ℝ, h (s - a) = h (s - r) := fun s ↦ by
    have heq : s - a = (s - r) + ((-⌊a / L⌋ : ℤ) : ℝ) * L := by
      dsimp [r]; push_cast; ring
    rw [heq, hshift_z]
  have hcongr : ∫⁻ s in Ioc 0 L, h (s - a) = ∫⁻ s in Ioc 0 L, h (s - r) :=
    lintegral_congr hred
  rw [hcongr]
  have hsplit1 : Ioc (0 : ℝ) L = Ioc 0 r ∪ Ioc r L := (Ioc_union_Ioc_eq_Ioc hr0 hrL.le).symm
  have hsplit2 : Ioc (0 : ℝ) L = Ioc 0 (L - r) ∪ Ioc (L - r) L :=
    (Ioc_union_Ioc_eq_Ioc (sub_nonneg.mpr hrL.le) (by linarith)).symm
  have hdisj1 : Disjoint (Ioc (0 : ℝ) r) (Ioc r L) := Ioc_disjoint_Ioc_of_le le_rfl
  have hdisj2 : Disjoint (Ioc (0 : ℝ) (L - r)) (Ioc (L - r) L) := Ioc_disjoint_Ioc_of_le le_rfl
  have hL_eq : ∫⁻ s in Ioc 0 L, h (s - r) =
      (∫⁻ s in Ioc 0 r, h (s - r)) + (∫⁻ s in Ioc r L, h (s - r)) := by
    rw [hsplit1, Measure.restrict_union hdisj1 measurableSet_Ioc, lintegral_add_measure]
  have hR_eq : ∫⁻ s in Ioc 0 L, h s =
      (∫⁻ s in Ioc 0 (L - r), h s) + (∫⁻ s in Ioc (L - r) L, h s) := by
    rw [hsplit2, Measure.restrict_union hdisj2 measurableSet_Ioc, lintegral_add_measure]
  have hp1 : (∫⁻ s in Ioc 0 r, h (s - r)) = (∫⁻ s in Ioc (L - r) L, h s) := by
    have hpre : (fun s : ℝ ↦ s + (L - r)) ⁻¹' Ioc (L - r) L = Ioc 0 r := by
      ext s; simp only [Set.mem_preimage, Set.mem_Ioc]; constructor <;> intro ⟨h1, h2⟩ <;>
        exact ⟨by linarith, by linarith⟩
    have hmp := (measurePreserving_add_right volume (L - r)).setLIntegral_comp_preimage_emb
      (measurableEmbedding_addRight (L - r)) h (Ioc (L - r) L)
    rw [hpre] at hmp
    rw [← hmp]
    refine lintegral_congr fun s ↦ ?_
    rw [show s + (L - r) = (s - r) + L by ring, hper]
  have hp2 : (∫⁻ s in Ioc r L, h (s - r)) = (∫⁻ s in Ioc 0 (L - r), h s) := by
    have hpre : (fun s : ℝ ↦ s - r) ⁻¹' Ioc 0 (L - r) = Ioc r L := by
      ext s; simp only [Set.mem_preimage, Set.mem_Ioc]; constructor <;> intro ⟨h1, h2⟩ <;>
        exact ⟨by linarith, by linarith⟩
    have hmp := (measurePreserving_sub_right volume r).setLIntegral_comp_preimage_emb
      (measurableEmbedding_subRight r) h (Ioc 0 (L - r))
    rwa [hpre] at hmp
  rw [hL_eq, hR_eq, hp1, hp2, add_comm]

/-- 3D periodic translation invariance of `torusMeas L` for `ENNReal`-valued periodic functions. -/
private lemma torusLintegral_sub_eq {L : ℝ} (hL : 0 < L) {h : Vec3 → ℝ≥0∞}
    (hm : Measurable h)
    (hper : ∀ x : Vec3, ∀ i : Fin 3, h (Function.update x i (x i + L)) = h x) (y : Vec3) :
    ∫⁻ p : Tri3, h (toVec3 p - y) ∂torusMeas L = ∫⁻ p : Tri3, h (toVec3 p) ∂torusMeas L := by
  set μ : Measure ℝ := volume.restrict (Ioc 0 L)
  have : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hm_shift : ∀ a : Vec3, Measurable (fun p : Tri3 ↦ h (toVec3 p - a)) := fun a ↦
    hm.comp (continuous_toVec3.sub continuous_const).measurable
  change ∫⁻ p : Tri3, h (toVec3 p - y) ∂μ.prod (μ.prod μ) =
    ∫⁻ p : Tri3, h (toVec3 p) ∂μ.prod (μ.prod μ)
  have s0 : ∫⁻ p : Tri3, h (toVec3 p - y) ∂μ.prod (μ.prod μ) =
      ∫⁻ p : Tri3, h (toVec3 p - ![0, y 1, y 2]) ∂μ.prod (μ.prod μ) := by
    rw [lintegral_prod_symm _ (hm_shift y).aemeasurable,
      lintegral_prod_symm _ (hm_shift ![0, y 1, y 2]).aemeasurable]
    refine lintegral_congr fun q ↦ ?_
    have h1 := lintegral_Ioc_periodic_sub hL (a := y 0)
      (h := fun s ↦ h ![s, q.1 - y 1, q.2 - y 2]) fun s ↦ by
        have := hper ![s, q.1 - y 1, q.2 - y 2] 0
        have heq : Function.update ![s, q.1 - y 1, q.2 - y 2] 0
            (![s, q.1 - y 1, q.2 - y 2] 0 + L) = ![s + L, q.1 - y 1, q.2 - y 2] := by
          ext j; fin_cases j <;> simp
        rwa [heq] at this
    refine (lintegral_congr fun s ↦ congrArg h ?_).trans (h1.trans (lintegral_congr fun s ↦
      congrArg h ?_))
    · ext j; fin_cases j <;> simp [toVec3, Pi.sub_apply]
    · ext j; fin_cases j <;> simp [toVec3, Pi.sub_apply]
  have s1 : ∫⁻ p : Tri3, h (toVec3 p - ![0, y 1, y 2]) ∂μ.prod (μ.prod μ) =
      ∫⁻ p : Tri3, h (toVec3 p - ![0, 0, y 2]) ∂μ.prod (μ.prod μ) := by
    rw [lintegral_prod _ (hm_shift ![0, y 1, y 2]).aemeasurable,
      lintegral_prod _ (hm_shift ![0, 0, y 2]).aemeasurable]
    refine lintegral_congr fun a ↦ ?_
    have hma : ∀ v : Vec3, Measurable (fun q : ℝ × ℝ ↦ h (toVec3 (a, q) - v)) := fun v ↦
      (hm_shift v).comp (continuous_const.prodMk continuous_id).measurable
    rw [lintegral_prod_symm _ (hma ![0, y 1, y 2]).aemeasurable,
      lintegral_prod_symm _ (hma ![0, 0, y 2]).aemeasurable]
    refine lintegral_congr fun c ↦ ?_
    have h1 := lintegral_Ioc_periodic_sub hL (a := y 1)
      (h := fun s ↦ h ![a, s, c - y 2]) fun s ↦ by
        have := hper ![a, s, c - y 2] 1
        have heq : Function.update ![a, s, c - y 2] 1
            (![a, s, c - y 2] 1 + L) = ![a, s + L, c - y 2] := by
          ext j; fin_cases j <;> simp
        rwa [heq] at this
    refine (lintegral_congr fun s ↦ congrArg h ?_).trans (h1.trans (lintegral_congr fun s ↦
      congrArg h ?_))
    · ext j; fin_cases j <;> simp [toVec3, Pi.sub_apply]
    · ext j; fin_cases j <;> simp [toVec3, Pi.sub_apply]
  have s2 : ∫⁻ p : Tri3, h (toVec3 p - ![0, 0, y 2]) ∂μ.prod (μ.prod μ) =
      ∫⁻ p : Tri3, h (toVec3 p) ∂μ.prod (μ.prod μ) := by
    rw [lintegral_prod _ (hm_shift ![0, 0, y 2]).aemeasurable,
      lintegral_prod (fun p : Tri3 ↦ h (toVec3 p))
        (hm.comp continuous_toVec3.measurable).aemeasurable]
    refine lintegral_congr fun a ↦ ?_
    have hma : ∀ v : Vec3, Measurable (fun q : ℝ × ℝ ↦ h (toVec3 (a, q) - v)) := fun v ↦
      (hm_shift v).comp (continuous_const.prodMk continuous_id).measurable
    rw [lintegral_prod _ (hma ![0, 0, y 2]).aemeasurable,
      lintegral_prod (fun q : ℝ × ℝ ↦ h (toVec3 (a, q)))
        ((hm.comp continuous_toVec3.measurable).comp
          (continuous_const.prodMk continuous_id).measurable).aemeasurable]
    refine lintegral_congr fun b ↦ ?_
    have h1 := lintegral_Ioc_periodic_sub hL (a := y 2)
      (h := fun s ↦ h ![a, b, s]) fun s ↦ by
        have := hper ![a, b, s] 2
        have heq : Function.update ![a, b, s] 2
            (![a, b, s] 2 + L) = ![a, b, s + L] := by
          ext j; fin_cases j <;> simp
        rwa [heq] at this
    refine (lintegral_congr fun s ↦ congrArg h ?_).trans (h1.trans (lintegral_congr fun s ↦
      congrArg h ?_))
    · ext j; fin_cases j <;> simp [toVec3, Pi.sub_apply]
    · ext j; fin_cases j <;> simp [toVec3]
  exact s0.trans (s1.trans s2)

/-- Periodic mollification `(ρ * f)(x) = ∫_{ℝ³} ρ(y) f(x - y) dy` on `ℝ³`. -/
noncomputable def torusMollify (ρ f : Vec3 → ℝ) (x : Vec3) : ℝ :=
  ∫ y : Vec3, ρ y * f (x - y)

lemma torusMollify_isPeriodicExt3 {L : ℝ} {ρ f : Vec3 → ℝ} (hper : IsPeriodicExt3 L f) :
    IsPeriodicExt3 L (torusMollify ρ f) := fun x i ↦ by
  unfold torusMollify
  congr 1; funext y; congr 1
  have heq : Function.update x i (x i + L) - y =
      Function.update (x - y) i ((x - y) i + L) := by
    ext j; by_cases h : j = i <;> simp [h]; ring
  rw [heq, hper]

/-- **Periodic `L^q(𝕋³)` Mollification Contraction (`1 ≤ q < ∞`)**:
for any normalized nonnegative kernel `ρ ∈ L¹(ℝ³)` (`ρ ≥ 0, ∫ ρ = 1`) and any `L`-periodic
measurable `f ∈ L^q(𝕋³)`, **`‖ρ * f‖_{L^q(𝕋³)} ≤ ‖f‖_{L^q(𝕋³)}`**!
(Used directly in both the weak Sobolev embedding `W^{1,2}(𝕋³) ↪ L⁶(𝕋³)` and the
Prodi–Serrin mollified-driver regularity bootstrap!)
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Appendix C.4 (Young's inequality for periodic mollification)"
  (relation := adapted)]
theorem torusMollify_lq_le {L q : ℝ} (hL : 0 < L) (hq : 1 ≤ q) {ρ f : Vec3 → ℝ}
    (hρ_nn : ∀ y, 0 ≤ ρ y)
    (hρ_int : Integrable ρ volume)
    (hρ_one : ∫ y : Vec3, ρ y = 1)
    (hf_per : IsPeriodicExt3 L f)
    (hf_meas : Measurable f)
    (hf_lp : MemLp (fun p ↦ f (toVec3 p)) (ENNReal.ofReal q) (torusMeas L)) :
    ∫⁻ p : Tri3, ‖torusMollify ρ f (toVec3 p)‖ₑ ^ q ∂torusMeas L ≤
      ∫⁻ p : Tri3, ‖f (toVec3 p)‖ₑ ^ q ∂torusMeas L := by
  have hq_pos : 0 < q := by linarith
  have hρ_lint : ∫⁻ y : Vec3, ‖ρ y‖ₑ = 1 := by
    have : (fun y : Vec3 ↦ ‖ρ y‖ₑ) = fun y ↦ ENNReal.ofReal (ρ y) :=
      funext fun y ↦ Real.enorm_eq_ofReal (hρ_nn y)
    rw [this, ← ofReal_integral_eq_lintegral_ofReal hρ_int (Eventually.of_forall hρ_nn),
      hρ_one, ENNReal.ofReal_one]
  have hρ_aem : AEMeasurable (fun y : Vec3 ↦ ‖ρ y‖ₑ) volume :=
    hρ_int.aestronglyMeasurable.aemeasurable.enorm
  have hpt : ∀ x : Vec3, ‖torusMollify ρ f x‖ₑ ^ q ≤
      ∫⁻ y : Vec3, ‖ρ y‖ₑ * ‖f (x - y)‖ₑ ^ q := fun x ↦ by
    have h1 : ‖torusMollify ρ f x‖ₑ ≤ ∫⁻ y : Vec3, ‖ρ y‖ₑ * ‖f (x - y)‖ₑ := by
      unfold torusMollify
      refine (enorm_integral_le_lintegral_enorm _).trans_eq ?_
      congr 1; funext y; rw [enorm_mul]
    by_cases hq1 : q = 1
    · subst hq1; simpa using h1
    · have hq_gt1 : 1 < q := lt_of_le_of_ne hq (Ne.symm hq1)
      have hqc : q.HolderConjugate (q / (q - 1)) :=
        Real.holderConjugate_iff.mpr
          ⟨hq_gt1, by field_simp [hq_pos.ne', (sub_pos.mpr hq_gt1).ne']; ring⟩
      have hfg := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hqc
        (f := fun y ↦ ‖ρ y‖ₑ ^ (1 / q) * ‖f (x - y)‖ₑ)
        (g := fun y ↦ ‖ρ y‖ₑ ^ (1 / (q / (q - 1))))
        ((hρ_aem.pow_const _).mul
          (hf_meas.comp (measurable_const.sub measurable_id)).enorm.aemeasurable)
        (hρ_aem.pow_const _)
      have hprod_eq : ∀ y : Vec3,
          (‖ρ y‖ₑ ^ (1 / q) * ‖f (x - y)‖ₑ) * ‖ρ y‖ₑ ^ (1 / (q / (q - 1))) =
            ‖ρ y‖ₑ * ‖f (x - y)‖ₑ := fun y ↦ by
        rw [mul_right_comm, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
          show 1 / q + 1 / (q / (q - 1)) = 1 by
            field_simp [hq_pos.ne', (sub_pos.mpr hq_gt1).ne']; ring,
          ENNReal.rpow_one]
      have hlhs : ∫⁻ y : Vec3, ‖ρ y‖ₑ * ‖f (x - y)‖ₑ ≤
          (∫⁻ y : Vec3, ‖ρ y‖ₑ * ‖f (x - y)‖ₑ ^ q) ^ (1 / q) := by
        have hp1 : ∀ y : Vec3, (‖ρ y‖ₑ ^ (1 / q) * ‖f (x - y)‖ₑ) ^ q =
            ‖ρ y‖ₑ * ‖f (x - y)‖ₑ ^ q := fun y ↦ by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq_pos.le,
            ← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
        have hp2 : ∀ y : Vec3, (‖ρ y‖ₑ ^ (1 / (q / (q - 1)))) ^ (q / (q - 1)) = ‖ρ y‖ₑ :=
          fun y ↦ by
            rw [← ENNReal.rpow_mul,
              one_div_mul_cancel (div_pos hq_pos (sub_pos.mpr hq_gt1)).ne', ENNReal.rpow_one]
        rw [show (fun y ↦ ‖ρ y‖ₑ * ‖f (x - y)‖ₑ) =
            fun y ↦ (‖ρ y‖ₑ ^ (1 / q) * ‖f (x - y)‖ₑ) * ‖ρ y‖ₑ ^ (1 / (q / (q - 1))) from
          funext fun y ↦ (hprod_eq y).symm]
        refine hfg.trans_eq ?_
        simp_rw [hp1, hp2, hρ_lint, ENNReal.one_rpow, mul_one]
      calc ‖torusMollify ρ f x‖ₑ ^ q
          ≤ (∫⁻ y : Vec3, ‖ρ y‖ₑ * ‖f (x - y)‖ₑ) ^ q :=
            ENNReal.rpow_le_rpow h1 hq_pos.le
        _ ≤ ((∫⁻ y : Vec3, ‖ρ y‖ₑ * ‖f (x - y)‖ₑ ^ q) ^ (1 / q)) ^ q :=
            ENNReal.rpow_le_rpow hlhs hq_pos.le
        _ = ∫⁻ y : Vec3, ‖ρ y‖ₑ * ‖f (x - y)‖ₑ ^ q := by
            rw [← ENNReal.rpow_mul, one_div_mul_cancel hq_pos.ne', ENNReal.rpow_one]
  have hm_prod : AEMeasurable (Function.uncurry fun (p : Tri3) (y : Vec3) ↦
      ‖ρ y‖ₑ * ‖f (toVec3 p - y)‖ₑ ^ q) ((torusMeas L).prod volume) := by
    have h1 : AEMeasurable (fun r : Tri3 × Vec3 ↦ ‖ρ r.2‖ₑ) ((torusMeas L).prod volume) :=
      hρ_aem.comp_snd (μ := torusMeas L)
    have h2 : Measurable (fun r : Tri3 × Vec3 ↦ ‖f (toVec3 r.1 - r.2)‖ₑ ^ q) :=
      (hf_meas.comp ((continuous_toVec3.comp continuous_fst).sub
        continuous_snd).measurable).enorm.pow_const q
    exact h1.mul h2.aemeasurable
  calc ∫⁻ p : Tri3, ‖torusMollify ρ f (toVec3 p)‖ₑ ^ q ∂torusMeas L
      ≤ ∫⁻ p : Tri3, ∫⁻ y : Vec3, ‖ρ y‖ₑ * ‖f (toVec3 p - y)‖ₑ ^ q ∂volume ∂torusMeas L :=
        lintegral_mono fun p ↦ hpt (toVec3 p)
    _ = ∫⁻ y : Vec3, ∫⁻ p : Tri3, ‖ρ y‖ₑ * ‖f (toVec3 p - y)‖ₑ ^ q ∂torusMeas L ∂volume :=
        lintegral_lintegral_swap hm_prod
    _ = ∫⁻ y : Vec3, ‖ρ y‖ₑ * ∫⁻ p : Tri3, ‖f (toVec3 p - y)‖ₑ ^ q ∂torusMeas L ∂volume := by
        refine lintegral_congr fun y ↦ lintegral_const_mul ‖ρ y‖ₑ ?_
        exact (hf_meas.comp (continuous_toVec3.sub continuous_const).measurable).enorm.pow_const q
    _ = ∫⁻ y : Vec3, ‖ρ y‖ₑ * ∫⁻ p : Tri3, ‖f (toVec3 p)‖ₑ ^ q ∂torusMeas L ∂volume := by
        refine lintegral_congr fun y ↦ congrArg (‖ρ y‖ₑ * ·) ?_
        exact torusLintegral_sub_eq hL (hf_meas.enorm.pow_const q)
          (fun x i ↦ by rw [hf_per x i]) y
    _ = (∫⁻ y : Vec3, ‖ρ y‖ₑ) * ∫⁻ p : Tri3, ‖f (toVec3 p)‖ₑ ^ q ∂torusMeas L :=
        lintegral_mul_const'' _ hρ_aem
    _ = ∫⁻ p : Tri3, ‖f (toVec3 p)‖ₑ ^ q ∂torusMeas L := by rw [hρ_lint, one_mul]

/-- **Periodic `L^∞(𝕋³)` Mollification Contraction (`q = ∞`)**:
for any normalized nonnegative kernel `ρ ∈ L¹(ℝ³)` and `L`-periodic `f ∈ L^∞(𝕋³)`,
**`‖ρ * f‖_{L^∞(𝕋³)} ≤ ‖f‖_{L^∞(𝕋³)}`**!
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Appendix C.4 (L^infty mollification contraction)"
  (relation := adapted)]
theorem torusMollify_linf_le {L : ℝ} (hL : 0 < L) {ρ f : Vec3 → ℝ}
    (hρ_nn : ∀ y, 0 ≤ ρ y)
    (hρ_int : Integrable ρ volume)
    (hρ_one : ∫ y : Vec3, ρ y = 1)
    (hf_per : IsPeriodicExt3 L f)
    (hf_meas : Measurable f)
    (hf_top : MemLp (fun p ↦ f (toVec3 p)) ⊤ (torusMeas L))
    (hmol_m : AEStronglyMeasurable (fun p ↦ torusMollify ρ f (toVec3 p)) (torusMeas L)) :
    torusLinfNorm L (torusMollify ρ f) ≤ torusLinfNorm L f := by
  set M := torusLinfNorm L f
  have hM_nn : 0 ≤ M := torusLinfNorm_nonneg L f
  have hρ_lint : ∫⁻ y : Vec3, ‖ρ y‖ₑ = 1 := by
    have : (fun y : Vec3 ↦ ‖ρ y‖ₑ) = fun y ↦ ENNReal.ofReal (ρ y) :=
      funext fun y ↦ Real.enorm_eq_ofReal (hρ_nn y)
    rw [this, ← ofReal_integral_eq_lintegral_ofReal hρ_int (Eventually.of_forall hρ_nn),
      hρ_one, ENNReal.ofReal_one]
  let B : Set (Tri3 × Vec3) := {q | M < |f (toVec3 q.1 - q.2)|}
  have hBm : MeasurableSet B := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp
      (hf_meas.comp ((continuous_toVec3.comp continuous_fst).sub
        continuous_snd).measurable))
  have hB_zero : ((torusMeas L).prod volume) B = 0 := by
    rw [Measure.prod_apply_symm hBm]
    refine (lintegral_congr fun y ↦ ?_).trans lintegral_zero
    have hper_ind : ∀ x : Vec3, ∀ i : Fin 3,
        ({z : Vec3 | M < |f z|}).indicator (1 : Vec3 → ℝ≥0∞) (Function.update x i (x i + L)) =
          ({z : Vec3 | M < |f z|}).indicator (1 : Vec3 → ℝ≥0∞) x := fun x i ↦ by
      simp [Set.indicator, hf_per x i]
    have hind_eq := torusLintegral_sub_eq hL
      (h := ({z : Vec3 | M < |f z|}).indicator (1 : Vec3 → ℝ≥0∞))
      (measurable_const.indicator
        (measurableSet_lt measurable_const (continuous_abs.measurable.comp hf_meas))) hper_ind y
    have hmeas_y : torusMeas L ((fun x ↦ (x, y)) ⁻¹' B) =
        ∫⁻ p : Tri3, ({z : Vec3 | M < |f z|}).indicator (1 : Vec3 → ℝ≥0∞)
          (toVec3 p - y) ∂torusMeas L := by
      have hm_y : MeasurableSet ((fun x ↦ (x, y)) ⁻¹' B) :=
        hBm.preimage (measurable_id.prodMk measurable_const)
      rw [← lintegral_indicator_one hm_y]
      refine lintegral_congr fun p ↦ ?_
      simp [B, Set.indicator]
    rw [hmeas_y, hind_eq]
    have hm0 : MeasurableSet {p : Tri3 | M < |f (toVec3 p)|} :=
      measurableSet_lt measurable_const
        (continuous_abs.measurable.comp (hf_meas.comp continuous_toVec3.measurable))
    rw [show (fun p : Tri3 ↦ ({z : Vec3 | M < |f z|}).indicator (1 : Vec3 → ℝ≥0∞) (toVec3 p)) =
        ({p : Tri3 | M < |f (toVec3 p)|}).indicator (1 : Tri3 → ℝ≥0∞) by
          funext p; simp [Set.indicator],
      lintegral_indicator_one hm0]
    exact measure_mono_null (fun p hp ↦ not_le_of_gt hp)
      (ae_iff.mp (ae_abs_le_torusLinfNorm hf_top))
  have hae_prod : ∀ᵐ q : Tri3 × Vec3 ∂(torusMeas L).prod volume, |f (toVec3 q.1 - q.2)| ≤ M := by
    rw [ae_iff]
    have hsub : {q : Tri3 × Vec3 | ¬|f (toVec3 q.1 - q.2)| ≤ M} = B := by
      ext q; simp [B]
    rw [hsub, hB_zero]
  have hae_p : ∀ᵐ p : Tri3 ∂torusMeas L, ∀ᵐ y : Vec3 ∂volume, |f (toVec3 p - y)| ≤ M :=
    Measure.ae_ae_of_ae_prod hae_prod
  refine torusLinfNorm_le_of_ae_bound hM_nn hmol_m ?_
  filter_upwards [hae_p] with p hp
  have hbound : ‖torusMollify ρ f (toVec3 p)‖ₑ ≤ ENNReal.ofReal M := by
    unfold torusMollify
    calc ‖∫ y : Vec3, ρ y * f (toVec3 p - y)‖ₑ
        ≤ ∫⁻ y : Vec3, ‖ρ y * f (toVec3 p - y)‖ₑ := enorm_integral_le_lintegral_enorm _
      _ ≤ ∫⁻ y : Vec3, ‖ρ y‖ₑ * ENNReal.ofReal M := lintegral_mono_ae (by
          filter_upwards [hp] with y hy
          rw [enorm_mul, Real.enorm_eq_ofReal_abs (f (toVec3 p - y))]
          gcongr)
      _ = (∫⁻ y : Vec3, ‖ρ y‖ₑ) * ENNReal.ofReal M :=
          lintegral_mul_const'' _ hρ_int.aestronglyMeasurable.aemeasurable.enorm
      _ = ENNReal.ofReal M := by rw [hρ_lint, one_mul]
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
  simpa [Real.enorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _),
    ENNReal.toReal_ofReal hM_nn] using this

/-- Standard shrinking `ContDiffBump` sequence on `Vec3 = Fin 3 → ℝ`. -/
private noncomputable def torusMollBump (n : ℕ) : ContDiffBump (0 : Vec3) :=
  { rIn := (2 * ((n : ℝ) + 1))⁻¹
    rOut := ((n : ℝ) + 1)⁻¹
    rIn_pos := by positivity
    rIn_lt_rOut := by
      rw [inv_lt_inv₀ (by positivity) (by positivity)]
      linarith }

private lemma torusMollBump_rOut_tendsto :
    Tendsto (fun n : ℕ ↦ (torusMollBump n).rOut) atTop (𝓝 0) :=
  (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun n ↦ by
    dsimp [torusMollBump]; exact one_div _

private lemma torusMollBump_ratio (n : ℕ) :
    (torusMollBump n).rOut ≤ 2 * (torusMollBump n).rIn := by
  dsimp [torusMollBump]
  have h : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  field_simp [h.ne']; exact le_rfl

/-- Measurable equivalence `Tri3 = ℝ × ℝ × ℝ ≃ᵐ Vec3 = Fin 3 → ℝ` matching `toVec3`. -/
private def tri3EquivVec3 : Tri3 ≃ᵐ Vec3 :=
  let e1 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0
  let e2 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0
  let e3 := MeasurableEquiv.funUnique (Fin 1) ℝ
  (e1.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
    (e2.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) e3)))).symm

private lemma tri3EquivVec3_apply (p : Tri3) : tri3EquivVec3 p = toVec3 p := by
  ext i; fin_cases i <;> rfl

private lemma measurePreserving_toVec3 :
    MeasurePreserving toVec3 (volume : Measure Tri3) (volume : Measure Vec3) := by
  have h1 := measurePreserving_piFinSuccAbove (fun _ : Fin 3 ↦ (volume : Measure ℝ)) 0
  have h2 := measurePreserving_piFinSuccAbove (fun _ : Fin 2 ↦ (volume : Measure ℝ)) 0
  have h3 := volume_preserving_funUnique (Fin 1) ℝ
  have h23 : MeasurePreserving
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0).trans
        (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
          (MeasurableEquiv.funUnique (Fin 1) ℝ)))
      (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
    h2.trans ((MeasurePreserving.id (volume : Measure ℝ)).prod h3)
  have hcomp : MeasurePreserving (tri3EquivVec3.symm : Vec3 → Tri3)
      (volume : Measure Vec3) (volume : Measure Tri3) := by
    have hprod : MeasurePreserving
        (Prod.map id (⇑((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 ↦ ℝ) 0).trans
          (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
            (MeasurableEquiv.funUnique (Fin 1) ℝ)))))
        ((volume : Measure ℝ).prod (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)))
        ((volume : Measure ℝ).prod ((volume : Measure ℝ).prod (volume : Measure ℝ))) :=
      (MeasurePreserving.id (volume : Measure ℝ)).prod h23
    exact hprod.comp h1
  have hsym := hcomp.symm tri3EquivVec3.symm
  have heq : (tri3EquivVec3 : Tri3 → Vec3) = toVec3 := funext tri3EquivVec3_apply
  rwa [show (tri3EquivVec3.symm.symm : Tri3 → Vec3) = toVec3 from heq] at hsym

private lemma measurePreserving_toVec3_torus (L : ℝ) :
    MeasurePreserving toVec3 (torusMeas L)
      ((volume : Measure Vec3).restrict (Set.univ.pi fun _ : Fin 3 ↦ Ioc (0 : ℝ) L)) := by
  rw [torusMeas_eq_restrict]
  have hpre : tri3EquivVec3 ⁻¹' (Set.univ.pi fun _ : Fin 3 ↦ Ioc (0 : ℝ) L) =
      Ioc (0 : ℝ) L ×ˢ (Ioc (0 : ℝ) L ×ˢ Ioc (0 : ℝ) L) := by
    ext p
    simp only [Set.mem_preimage, tri3EquivVec3_apply, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h; exact ⟨h 0, h 1, h 2⟩
    · intro ⟨h0, h1, h2⟩ i; fin_cases i <;> assumption
  have hmp : MeasurePreserving tri3EquivVec3 volume volume := by
    have heq : (tri3EquivVec3 : Tri3 → Vec3) = toVec3 := funext tri3EquivVec3_apply
    rw [heq]; exact measurePreserving_toVec3
  have hr := hmp.restrict_preimage_emb tri3EquivVec3.measurableEmbedding
    (Set.univ.pi fun _ : Fin 3 ↦ Ioc (0 : ℝ) L)
  rw [hpre] at hr
  have heq : (tri3EquivVec3 : Tri3 → Vec3) = toVec3 := funext tri3EquivVec3_apply
  rwa [heq] at hr

/-- Periodic functions in `L²(𝕋³)` are locally integrable on all of `ℝ³`. -/
lemma locallyIntegrable_of_periodic_l2 {L : ℝ} (hL : 0 < L) {f : Vec3 → ℝ}
    (hf_per : IsPeriodicExt3 L f) (hf_meas : Measurable f)
    (hf_l2 : MemLp (fun p ↦ f (toVec3 p)) 2 (torusMeas L)) :
    LocallyIntegrable f volume := by
  have hf_l1 : Integrable (fun p ↦ f (toVec3 p)) (torusMeas L) :=
    hf_l2.integrable (by norm_num)
  have hI_fin : ∫⁻ p : Tri3, ‖f (toVec3 p)‖ₑ ∂torusMeas L < ∞ :=
    hf_l1.hasFiniteIntegral
  have hcube : ∀ m : Fin 3 → ℤ,
      ∫⁻ x in Set.univ.pi (fun i ↦ Ioc ((m i : ℝ) * L) ((m i : ℝ) * L + L)), ‖f x‖ₑ < ∞ := by
    intro m
    let shift : Vec3 := fun i ↦ (m i : ℝ) * L
    have hpre : (fun x : Vec3 ↦ x - shift) ⁻¹'
        (Set.univ.pi fun _ : Fin 3 ↦ Ioc (0 : ℝ) L) =
        Set.univ.pi (fun i ↦ Ioc ((m i : ℝ) * L) ((m i : ℝ) * L + L)) := by
      ext x; simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_Ioc, Pi.sub_apply, shift]
      exact forall_congr' fun i ↦ by
        constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    have hf_shift : ∀ x : Vec3, f (x - shift) = f x := fun x ↦ by
      have h0 := isPeriodicExt3_sub_shift hf_per x 0 (-m 0)
      have h1 := isPeriodicExt3_sub_shift hf_per
        (Function.update x 0 (x 0 + (-m 0 : ℤ) * L)) 1 (-m 1)
      have h2 := isPeriodicExt3_sub_shift hf_per
        (Function.update (Function.update x 0 (x 0 + (-m 0 : ℤ) * L)) 1
          (x 1 + (-m 1 : ℤ) * L)) 2 (-m 2)
      have heq : Function.update (Function.update (Function.update x 0 (x 0 + (-m 0 : ℤ) * L)) 1
          (x 1 + (-m 1 : ℤ) * L)) 2 (x 2 + (-m 2 : ℤ) * L) = x - shift := by
        ext j; fin_cases j <;> simp [shift] <;> ring
      rw [← heq]; exact (h2.trans (by simpa using h1)).trans h0
    have he_mp := measurePreserving_toVec3_torus L
    have hcongr_c : ∫⁻ x in Set.univ.pi (fun i ↦ Ioc ((m i : ℝ) * L) ((m i : ℝ) * L + L)),
          ‖f x‖ₑ =
        ∫⁻ x in Set.univ.pi (fun i ↦ Ioc ((m i : ℝ) * L) ((m i : ℝ) * L + L)),
          ‖f (x - shift)‖ₑ :=
      lintegral_congr fun x ↦ by rw [hf_shift x]
    rw [hcongr_c, ← hpre]
    have hmp_sub := measurePreserving_sub_right volume shift
    rw [hmp_sub.setLIntegral_comp_preimage_emb (measurableEmbedding_subRight shift)
      (fun x ↦ ‖f x‖ₑ) _]
    exact lt_of_eq_of_lt (by rw [← he_mp.lintegral_comp hf_meas.enorm]) hI_fin
  intro x
  let N : Fin 3 → ℤ := fun i ↦ ⌊x i / L⌋ - 1
  let U : Set Vec3 := Set.univ.pi fun i ↦ Ioo ((N i : ℝ) * L) ((N i : ℝ) * L + 3 * L)
  have hxU : x ∈ U := fun i _ ↦ by
    have hfl := Int.floor_le (x i / L)
    have hlt := Int.lt_floor_add_one (x i / L)
    dsimp [N]; push_cast
    constructor <;> nlinarith [div_mul_cancel₀ (x i) hL.ne']
  have hUo : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  refine ⟨U, hUo.mem_nhds hxU, hf_meas.aestronglyMeasurable, ?_⟩
  let Q : (Fin 3 → Fin 3) → Set Vec3 := fun t ↦
    Set.univ.pi fun i ↦ Ioc (((N i + (t i : ℤ)) : ℝ) * L) (((N i + (t i : ℤ)) : ℝ) * L + L)
  have hcov : U ⊆ ⋃ t : Fin 3 → Fin 3, Q t := fun y hy ↦ by
    let t : Fin 3 → Fin 3 := fun i ↦
      if y i ≤ (N i : ℝ) * L + L then 0
      else if y i ≤ (N i : ℝ) * L + 2 * L then 1
      else 2
    refine Set.mem_iUnion.mpr ⟨t, fun i _ ↦ ?_⟩
    have ⟨h1, h2⟩ := hy i (Set.mem_univ _)
    dsimp [t]; split_ifs with ha hb
    · simp only [Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, CharP.cast_eq_zero,
        Int.cast_zero, add_zero, Set.mem_Ioc]
      exact ⟨h1, ha⟩
    · simp; constructor <;> linarith
    · simp; constructor <;> linarith
  have htsum_fin : (∑' t : Fin 3 → Fin 3, ∫⁻ y in Q t, ‖f y‖ₑ) < ∞ := by
    rw [tsum_fintype]
    exact ENNReal.sum_lt_top.mpr fun t _ ↦ by simpa [Q] using hcube (fun i ↦ N i + (t i : ℤ))
  exact lt_of_le_of_lt (lintegral_mono_set hcov)
    (lt_of_le_of_lt (lintegral_iUnion_le Q fun y ↦ ‖f y‖ₑ) htsum_fin)

/-- **Unconditional 3D Weak Sobolev Embedding `W^{1,2}(𝕋³) ↪ L⁶(𝕋³)`** (scalar, NO `C¹`!):
for ANY `L > 0` and ANY `u ∈ MemPeriodicW12 L u g`:
1. `MemLp (fun p ↦ u (toVec3 p)) 6 (torusMeas L)`, and
2. **`torusLpNorm L 6 u ≤ L⁻¹ * torusLpNorm L 2 u + 4 * √(∫_{𝕋³} (g₀² + g₁² + g₂²))`**!
Proved via periodic bump mollification (`torusMollify_lq_le`), weak-derivative commutation,
`torus_sobolev_l6_scalar`, `ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable`,
and Fatou's lemma. See [evans2010], Section 5.6.1, Theorem 1. -/
@[main_result, cite evans2010 "Section 5.6.1, Theorem 1 (W^{1,2}(T^3) -> L^6(T^3))"]
theorem torus_sobolev_l6_w12_scalar {L : ℝ} (hL : 0 < L) {u : Vec3 → ℝ} {g : Fin 3 → Vec3 → ℝ}
    (hu : MemPeriodicW12 L u g)
    (hu_meas : Measurable u) (hg_meas : ∀ i : Fin 3, Measurable (g i)) :
    MemLp (fun p ↦ u (toVec3 p)) 6 (torusMeas L) ∧
    torusLpNorm L 6 u ≤
      L⁻¹ * torusLpNorm L 2 u +
      4 * Real.sqrt (torusIntegral3 L (fun x ↦ g 0 x ^ 2 + g 1 x ^ 2 + g 2 x ^ 2)) := by
  obtain ⟨hu_per, hg_per, hu_l2, hg_l2, hweak⟩ := hu
  set B : ℝ := L⁻¹ * torusLpNorm L 2 u +
    4 * Real.sqrt (torusIntegral3 L (fun x ↦ g 0 x ^ 2 + g 1 x ^ 2 + g 2 x ^ 2))
  have hB_nn : 0 ≤ B := add_nonneg
    (mul_nonneg (inv_nonneg.mpr hL.le) (torusLpNorm_nonneg L 2 u))
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  have hu_loc : LocallyIntegrable u volume :=
    locallyIntegrable_of_periodic_l2 hL hu_per hu_meas hu_l2
  have hg_loc : ∀ i : Fin 3, LocallyIntegrable (g i) volume := fun i ↦
    locallyIntegrable_of_periodic_l2 hL (hg_per i) (hg_meas i) (hg_l2 i)
  set CLM : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  let un : ℕ → Vec3 → ℝ := fun n ↦ torusMollify ((torusMollBump n).normed volume) u
  have hun_eq_conv : ∀ n, un n = (torusMollBump n).normed volume ⋆[CLM, volume] u :=
    fun _ ↦ rfl
  have hun_c1 : ∀ n, ContDiff ℝ 1 (un n) := fun n ↦ by
    rw [hun_eq_conv]
    exact (torusMollBump n).hasCompactSupport_normed.contDiff_convolution_left CLM
      (torusMollBump n).contDiff_normed hu_loc (n := 1)
  have hun_pd : ∀ n (i : Fin 3) (x : Vec3),
      partial3 i (un n) x = torusMollify ((torusMollBump n).normed volume) (g i) x := by
    intro n i x
    set η : Vec3 → ℝ := (torusMollBump n).normed volume
    have hη_cs : HasCompactSupport η := (torusMollBump n).hasCompactSupport_normed
    have hη_c1 : ContDiff ℝ 1 η := (torusMollBump n).contDiff_normed
    have hfderiv := hη_cs.hasFDerivAt_convolution_left CLM hη_c1 hu_loc x
    have hint_fd : Integrable (fun y : Vec3 ↦
        CLM.precompL Vec3 (fderiv ℝ η y) (u (x - y))) volume :=
      (hη_cs.fderiv ℝ).convolutionExists_left (CLM.precompL Vec3)
        (hη_c1.continuous_fderiv (by decide)) hu_loc x
    have hpd_lhs : partial3 i (un n) x = ∫ y : Vec3, partial3 i η y * u (x - y) := by
      unfold partial3
      rw [hun_eq_conv, hfderiv.fderiv]
      change (∫ y : Vec3, CLM.precompL Vec3 (fderiv ℝ η y) (u (x - y)))
        (Pi.single i 1) = _
      rw [ContinuousLinearMap.integral_apply hint_fd]
      simp [CLM, ContinuousLinearMap.precompL_apply, mul_comm]
    let ψ : Vec3 → ℝ := fun z ↦ η (x - z)
    have hψ_c1 : ContDiff ℝ 1 ψ := hη_c1.comp (contDiff_const.sub contDiff_id)
    have hψ_cs : HasCompactSupport ψ := hη_cs.comp_homeomorph (Homeomorph.subLeft x)
    have hpd_ψ : ∀ z : Vec3, partial3 i ψ z = -partial3 i η (x - z) := fun z ↦ by
      unfold partial3
      have hs : HasFDerivAt (fun w : Vec3 ↦ x - w) (-ContinuousLinearMap.id ℝ _) z := by
        simpa using (hasFDerivAt_const (𝕜 := ℝ) x z).sub (hasFDerivAt_id (𝕜 := ℝ) z)
      have hc := (hη_c1.differentiable (by decide) (x - z)).hasFDerivAt.comp z hs
      change (fderiv ℝ (η ∘ fun w ↦ x - w) z) (Pi.single i 1) = _
      rw [hc.fderiv]; simp
    calc partial3 i (un n) x
        = ∫ y : Vec3, partial3 i η y * u (x - y) := hpd_lhs
      _ = ∫ z : Vec3, partial3 i η (x - z) * u z :=
          (integral_sub_left_eq_self (fun y ↦ partial3 i η y * u (x - y)) volume x).symm |>
            fun h ↦ by simpa only [sub_sub_cancel] using h
      _ = -∫ z : Vec3, u z * partial3 i ψ z := by
          rw [← integral_neg]; congr 1; funext z; rw [hpd_ψ z]; ring
      _ = ∫ z : Vec3, g i z * ψ z := by rw [hweak i ψ hψ_c1 hψ_cs, neg_neg]
      _ = ∫ y : Vec3, η y * g i (x - y) := by
          rw [← integral_sub_left_eq_self (fun z ↦ g i z * ψ z) volume x]
          congr 1; funext y; dsimp [ψ]; rw [sub_sub_cancel, mul_comm]
      _ = torusMollify η (g i) x := rfl
  have hun_l6_bd : ∀ n : ℕ, ∫⁻ p : Tri3, ‖un n (toVec3 p)‖ₑ ^ (6 : ℝ) ∂torusMeas L ≤
      ENNReal.ofReal (B ^ 6) := fun n ↦ by
    set η : Vec3 → ℝ := (torusMollBump n).normed volume
    have hη_nn : ∀ y, 0 ≤ η y := fun y ↦ (torusMollBump n).nonneg_normed y
    have hη_int : Integrable η volume := (torusMollBump n).integrable_normed
    have hη_one : ∫ y : Vec3, η y = 1 := (torusMollBump n).integral_normed
    have hsob := torus_sobolev_l6_scalar hL (f := un n)
      (fun p _ ↦ ((hun_c1 n).differentiable (by decide)) (toVec3 p))
      ((hun_c1 n).continuous.comp continuous_toVec3).continuousOn
      (fun i ↦ by
        have hc_gi : Continuous (partial3 i (un n)) := by
          have : partial3 i (un n) = fun x ↦ fderiv ℝ (un n) x (Pi.single i 1) := rfl
          rw [this]
          exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).continuous.comp
            ((hun_c1 n).continuous_fderiv (by decide))
        exact (hc_gi.comp continuous_toVec3).continuousOn)
    have h2_le : torusLpNorm L 2 (un n) ≤ torusLpNorm L 2 u := by
      have hl := torusMollify_lq_le hL (by norm_num : (1 : ℝ) ≤ 2) hη_nn hη_int hη_one
        hu_per hu_meas (by simpa using hu_l2)
      have h1 : torusIntegral3 L (fun x ↦ |un n x| ^ (2 : ℝ)) ≤
          torusIntegral3 L (fun x ↦ |u x| ^ (2 : ℝ)) := by
        have hi_un : Integrable (fun p : Tri3 ↦ |un n (toVec3 p)| ^ (2 : ℝ)) (torusMeas L) :=
          integrable_torusMeas_of_continuousOn (f := fun x ↦ |un n x| ^ (2 : ℝ))
            (((hun_c1 n).continuous.comp continuous_toVec3).continuousOn.abs.rpow_const
              fun _ _ ↦ Or.inr (by norm_num))
        have hi_u : Integrable (fun p : Tri3 ↦ |u (toVec3 p)| ^ (2 : ℝ)) (torusMeas L) := by
          simpa [Real.norm_eq_abs] using
            hu_l2.integrable_norm_rpow (by norm_num) (by norm_num)
        unfold torusIntegral3
        rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ by positivity)]
        rw [ofReal_integral_eq_lintegral_ofReal hi_un (Eventually.of_forall fun _ ↦ by positivity),
          ofReal_integral_eq_lintegral_ofReal hi_u (Eventually.of_forall fun _ ↦ by positivity)]
        simpa [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _)] using hl
      exact Real.rpow_le_rpow (torusIntegral3_nonneg fun _ _ ↦ by positivity) h1 (by norm_num)
    have hg_le : ∀ i : Fin 3, torusIntegral3 L (fun x ↦ partial3 i (un n) x ^ 2) ≤
        torusIntegral3 L (fun x ↦ g i x ^ 2) := fun i ↦ by
      have hl := torusMollify_lq_le hL (by norm_num : (1 : ℝ) ≤ 2) hη_nn hη_int hη_one
        (hg_per i) (hg_meas i) (by simpa using hg_l2 i)
      have heq_i : partial3 i (un n) = torusMollify η (g i) := funext (hun_pd n i)
      have hc_gi : Continuous (partial3 i (un n)) := by
        change Continuous (fun x ↦ fderiv ℝ (un n) x (Pi.single i 1))
        exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).continuous.comp
          ((hun_c1 n).continuous_fderiv (by decide))
      have hi_l : Integrable (fun p : Tri3 ↦ partial3 i (un n) (toVec3 p) ^ 2) (torusMeas L) :=
        integrable_torusMeas_of_continuousOn (f := fun x ↦ partial3 i (un n) x ^ 2)
          ((hc_gi.comp continuous_toVec3).continuousOn.pow 2)
      have hi_r : Integrable (fun p : Tri3 ↦ g i (toVec3 p) ^ 2) (torusMeas L) := by
        simpa [Real.norm_eq_abs, sq_abs] using
          (hg_l2 i).integrable_norm_rpow (by norm_num) (by norm_num)
      unfold torusIntegral3
      rw [← ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)]
      rw [ofReal_integral_eq_lintegral_ofReal hi_l (Eventually.of_forall fun _ ↦ sq_nonneg _),
        ofReal_integral_eq_lintegral_ofReal hi_r (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      simpa [heq_i, Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _),
        show ∀ x : ℝ, |x| ^ (2 : ℝ) = x ^ 2 from fun x ↦ by norm_cast; exact sq_abs x] using hl
    have hgrad_le : Real.sqrt (torusIntegral3 L (fun x ↦
          partial3 0 (un n) x ^ 2 + partial3 1 (un n) x ^ 2 + partial3 2 (un n) x ^ 2)) ≤
        Real.sqrt (torusIntegral3 L (fun x ↦ g 0 x ^ 2 + g 1 x ^ 2 + g 2 x ^ 2)) := by
      refine Real.sqrt_le_sqrt ?_
      have hi_u : ∀ i : Fin 3,
          Integrable (fun p : Tri3 ↦ partial3 i (un n) (toVec3 p) ^ 2) (torusMeas L) := fun i ↦ by
        have hc_gi : Continuous (partial3 i (un n)) := by
          change Continuous (fun x ↦ fderiv ℝ (un n) x (Pi.single i 1))
          exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).continuous.comp
            ((hun_c1 n).continuous_fderiv (by decide))
        exact integrable_torusMeas_of_continuousOn (f := fun x ↦ partial3 i (un n) x ^ 2)
          ((hc_gi.comp continuous_toVec3).continuousOn.pow 2)
      have hi_g : ∀ i : Fin 3, Integrable (fun p : Tri3 ↦ g i (toVec3 p) ^ 2) (torusMeas L) :=
        fun i ↦ by
          simpa [Real.norm_eq_abs, sq_abs] using
            (hg_l2 i).integrable_norm_rpow (by norm_num) (by norm_num)
      have hL_sp : torusIntegral3 L (fun x ↦
            partial3 0 (un n) x ^ 2 + partial3 1 (un n) x ^ 2 + partial3 2 (un n) x ^ 2) =
          torusIntegral3 L (fun x ↦ partial3 0 (un n) x ^ 2) +
          torusIntegral3 L (fun x ↦ partial3 1 (un n) x ^ 2) +
          torusIntegral3 L (fun x ↦ partial3 2 (un n) x ^ 2) := by
        unfold torusIntegral3
        have ha1 := integral_add ((hi_u 0).add (hi_u 1)) (hi_u 2)
        have ha2 := integral_add (hi_u 0) (hi_u 1)
        exact ha1.trans (congrArg₂ (· + ·) ha2 rfl)
      have hR_sp : torusIntegral3 L (fun x ↦ g 0 x ^ 2 + g 1 x ^ 2 + g 2 x ^ 2) =
          torusIntegral3 L (fun x ↦ g 0 x ^ 2) +
          torusIntegral3 L (fun x ↦ g 1 x ^ 2) +
          torusIntegral3 L (fun x ↦ g 2 x ^ 2) := by
        unfold torusIntegral3
        have ha1 := integral_add ((hi_g 0).add (hi_g 1)) (hi_g 2)
        have ha2 := integral_add (hi_g 0) (hi_g 1)
        exact ha1.trans (congrArg₂ (· + ·) ha2 rfl)
      rw [hL_sp, hR_sp]
      exact add_le_add (add_le_add (hg_le 0) (hg_le 1)) (hg_le 2)
    have hbd6 : torusLpNorm L 6 (un n) ≤ B :=
      hsob.trans (add_le_add (mul_le_mul_of_nonneg_left h2_le (inv_nonneg.mpr hL.le))
        (mul_le_mul_of_nonneg_left hgrad_le (by norm_num)))
    have hpow6 : torusIntegral3 L (fun x ↦ |un n x| ^ (6 : ℝ)) ≤ B ^ 6 := by
      have heq6 : torusLpNorm L 6 (un n) ^ 6 = torusIntegral3 L (fun x ↦ |un n x| ^ (6 : ℝ)) := by
        dsimp [torusLpNorm]
        rw [← Real.rpow_natCast, ← Real.rpow_mul (torusIntegral3_nonneg fun _ _ ↦ by positivity)]
        norm_num
      rw [← heq6]
      exact pow_le_pow_left₀ (torusLpNorm_nonneg L 6 (un n)) hbd6 6
    have hi6 : Integrable (fun p : Tri3 ↦ |un n (toVec3 p)| ^ (6 : ℝ)) (torusMeas L) :=
      integrable_torusMeas_of_continuousOn (f := fun x ↦ |un n x| ^ (6 : ℝ))
        (((hun_c1 n).continuous.comp continuous_toVec3).continuousOn.abs.rpow_const
          fun _ _ ↦ Or.inr (by norm_num))
    rw [show ∫⁻ p : Tri3, ‖un n (toVec3 p)‖ₑ ^ (6 : ℝ) ∂torusMeas L =
        ENNReal.ofReal (torusIntegral3 L (fun x ↦ |un n x| ^ (6 : ℝ))) by
      unfold torusIntegral3
      rw [ofReal_integral_eq_lintegral_ofReal hi6 (Eventually.of_forall fun _ ↦ by positivity)]
      congr 1; funext p
      rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]]
    exact ENNReal.ofReal_le_ofReal hpow6
  have hae_lim : ∀ᵐ p : Tri3 ∂torusMeas L,
      Tendsto (fun n ↦ ‖un n (toVec3 p)‖ₑ ^ (6 : ℝ)) atTop (𝓝 (‖u (toVec3 p)‖ₑ ^ (6 : ℝ))) := by
    have hae_r3 := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (φ := torusMollBump) (K := 2) torusMollBump_rOut_tendsto
      (Eventually.of_forall torusMollBump_ratio) hu_loc
    have hae_t3 : ∀ᵐ p : Tri3 ∂torusMeas L, Tendsto (fun n ↦ un n (toVec3 p)) atTop
        (𝓝 (u (toVec3 p))) :=
      (measurePreserving_toVec3_torus L).quasiMeasurePreserving.ae (ae_restrict_of_ae hae_r3)
    filter_upwards [hae_t3] with p hp
    exact (ENNReal.continuous_rpow_const (y := (6 : ℝ))).continuousAt.tendsto.comp hp.enorm
  have hfatou : ∫⁻ p : Tri3, ‖u (toVec3 p)‖ₑ ^ (6 : ℝ) ∂torusMeas L ≤ ENNReal.ofReal (B ^ 6) := by
    calc ∫⁻ p : Tri3, ‖u (toVec3 p)‖ₑ ^ (6 : ℝ) ∂torusMeas L
        = ∫⁻ p : Tri3, Filter.liminf (fun n ↦ ‖un n (toVec3 p)‖ₑ ^ (6 : ℝ)) atTop
            ∂torusMeas L := lintegral_congr_ae (by
              filter_upwards [hae_lim] with p hp; exact hp.liminf_eq.symm)
      _ ≤ Filter.liminf (fun n ↦ ∫⁻ p : Tri3, ‖un n (toVec3 p)‖ₑ ^ (6 : ℝ) ∂torusMeas L) atTop :=
          lintegral_liminf_le fun n ↦
            (((hun_c1 n).continuous.comp continuous_toVec3).measurable.enorm.pow_const _)
      _ ≤ ENNReal.ofReal (B ^ 6) :=
          liminf_le_of_frequently_le' (Eventually.of_forall hun_l6_bd).frequently
  have hmem6 : MemLp (fun p ↦ u (toVec3 p)) 6 (torusMeas L) := by
    have h6eq : (6 : ℝ≥0∞) = ENNReal.ofReal 6 := by norm_num
    rw [memLp_iff, h6eq]
    have h := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (p := ENNReal.ofReal 6)
      (f := fun p ↦ u (toVec3 p)) (μ := torusMeas L) (by norm_num) ENNReal.ofReal_ne_top
      (hu_meas.comp continuous_toVec3.measurable).aestronglyMeasurable).mpr
      (by rw [ENNReal.toReal_ofReal (by norm_num)]
          exact lt_of_le_of_lt hfatou ENNReal.ofReal_lt_top)
    exact h
  refine ⟨hmem6, ?_⟩
  rw [torusLpNorm_eq_eLpNorm_toReal (by norm_num) (by simpa using hmem6),
    show ENNReal.ofReal 6 = (6 : ℝ≥0∞) by norm_num]
  have he : eLpNorm (fun p ↦ u (toVec3 p)) 6 (torusMeas L) ≤ ENNReal.ofReal B := by
    rw [show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by norm_num,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (p := ENNReal.ofReal 6)
        (f := fun p ↦ u (toVec3 p)) (μ := torusMeas L) (by norm_num) ENNReal.ofReal_ne_top
        (hu_meas.comp continuous_toVec3.measurable).aestronglyMeasurable,
      ENNReal.toReal_ofReal (by norm_num)]
    calc (∫⁻ p : Tri3, ‖u (toVec3 p)‖ₑ ^ (6 : ℝ) ∂torusMeas L) ^ (1 / (6 : ℝ))
        ≤ (ENNReal.ofReal (B ^ 6)) ^ (1 / (6 : ℝ)) :=
          ENNReal.rpow_le_rpow hfatou (by norm_num)
      _ = ENNReal.ofReal B := by
          rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hB_nn 6) (by norm_num),
            ← Real.rpow_natCast, ← Real.rpow_mul hB_nn]
          norm_num
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  rwa [ENNReal.toReal_ofReal hB_nn] at this

/-- **Unconditional 3D Vector Weak Sobolev Embedding `W^{1,2}(𝕋³; ℝ³) ↪ L⁶(𝕋³; ℝ³)`**
(NO `C¹`!): `‖w‖_{L⁶(𝕋³)} ≤ 3 L⁻¹ ‖w‖_{L²(𝕋³)} + 12 ‖∇w‖_{L²(𝕋³)}`. Ref: [evans2010]. -/
@[main_result, cite evans2010 "Section 5.6.1, Theorem 1 (vector W^{1,2}(T^3) -> L^6(T^3))"]
theorem torus_sobolev_l6_w12_vec {L : ℝ} (hL : 0 < L)
    {w : Vec3 → Vec3} {dw : Fin 3 → Fin 3 → Vec3 → ℝ}
    (hw : MemPeriodicW12Vec L w dw)
    (hw_meas : ∀ k : Fin 3, Measurable (fun x ↦ w x k))
    (hdw_meas : ∀ k i : Fin 3, Measurable (dw k i)) :
    MemLp (fun p ↦ Real.sqrt (normSq3 (w (toVec3 p)))) 6 (torusMeas L) ∧
    torusLpNorm L 6 (fun x ↦ Real.sqrt (normSq3 (w x))) ≤
      3 * L⁻¹ * torusLpNorm L 2 (fun x ↦ Real.sqrt (normSq3 (w x))) +
      12 * Real.sqrt (torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dw k i x ^ 2)) := by
  have hk := fun k : Fin 3 ↦ torus_sobolev_l6_w12_scalar hL (hw k) (hw_meas k) (hdw_meas k)
  have hpt6 : ∀ x : Vec3,
      |Real.sqrt (normSq3 (w x))| ^ (6 : ℝ) ≤ 9 * (|w x 0| ^ 6 + |w x 1| ^ 6 + |w x 2| ^ 6) :=
    fun x ↦ by
      rw [abs_of_nonneg (Real.sqrt_nonneg _),
        show (6 : ℝ) = ((2 * 3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_mul,
        Real.sq_sqrt (normSq3_nonneg _)]
      have hs : ∀ k : Fin 3, |w x k| ^ 6 = w x k ^ 6 := fun k ↦ by
        rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, sq_abs, ← pow_mul]
      rw [hs 0, hs 1, hs 2]; dsimp [normSq3, dot3]
      nlinarith [sq_nonneg (w x 0 ^ 2 - w x 1 ^ 2), sq_nonneg (w x 1 ^ 2 - w x 2 ^ 2),
        sq_nonneg (w x 2 ^ 2 - w x 0 ^ 2),
        sq_nonneg (w x 0), sq_nonneg (w x 1), sq_nonneg (w x 2)]
  have hm_n : Measurable (fun p : Tri3 ↦ Real.sqrt (normSq3 (w (toVec3 p)))) :=
    Real.continuous_sqrt.measurable.comp (by
      unfold normSq3 dot3
      exact (((hw_meas 0).comp continuous_toVec3.measurable).mul
        ((hw_meas 0).comp continuous_toVec3.measurable)).add
        (((hw_meas 1).comp continuous_toVec3.measurable).mul
          ((hw_meas 1).comp continuous_toVec3.measurable)) |>.add
        (((hw_meas 2).comp continuous_toVec3.measurable).mul
          ((hw_meas 2).comp continuous_toVec3.measurable)))
  have hi_k6 : ∀ k : Fin 3, Integrable (fun p : Tri3 ↦ |w (toVec3 p) k| ^ 6) (torusMeas L) :=
    fun k ↦ by
      have h := (hk k).1.integrable_norm_rpow (by norm_num) (by norm_num)
      refine h.congr (Eventually.of_forall fun p ↦ ?_)
      simp only [Real.norm_eq_abs, ENNReal.toReal_ofNat]
      norm_cast
  have hi_n6 : Integrable (fun p : Tri3 ↦ |Real.sqrt (normSq3 (w (toVec3 p)))| ^ (6 : ℝ))
      (torusMeas L) :=
    (((hi_k6 0).add (hi_k6 1)).add (hi_k6 2)).const_mul 9 |>.mono'
      ((continuous_abs.measurable.comp hm_n).pow_const _).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (by positivity)]; exact hpt6 (toVec3 p))
  have hmem6 : MemLp (fun p : Tri3 ↦ Real.sqrt (normSq3 (w (toVec3 p)))) 6 (torusMeas L) := by
    rw [memLp_iff, show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by norm_num,
      eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) ENNReal.ofReal_ne_top
        hm_n.aestronglyMeasurable,
      ENNReal.toReal_ofReal (by norm_num)]
    have hl : ∫⁻ p : Tri3, ‖Real.sqrt (normSq3 (w (toVec3 p)))‖ₑ ^ (6 : ℝ) ∂torusMeas L =
        ENNReal.ofReal (torusIntegral3 L (fun x ↦ |Real.sqrt (normSq3 (w x))| ^ (6 : ℝ))) := by
      unfold torusIntegral3
      rw [ofReal_integral_eq_lintegral_ofReal hi_n6 (Eventually.of_forall fun _ ↦ by positivity)]
      congr 1; funext p
      rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
    exact hl.symm ▸ ENNReal.ofReal_lt_top
  refine ⟨hmem6, ?_⟩
  set B : ℝ := L⁻¹ * torusLpNorm L 2 (fun x ↦ Real.sqrt (normSq3 (w x))) +
    4 * Real.sqrt (torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dw k i x ^ 2))
  have hB_nn : 0 ≤ B := add_nonneg
    (mul_nonneg (inv_nonneg.mpr hL.le) (torusLpNorm_nonneg L 2 _))
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
  have hcomp_le : ∀ k : Fin 3, torusIntegral3 L (fun x ↦ |w x k| ^ 6) ≤ B ^ 6 := fun k ↦ by
    have h1 : torusLpNorm L 2 (fun x ↦ w x k) ≤
        torusLpNorm L 2 (fun x ↦ Real.sqrt (normSq3 (w x))) := by
      dsimp [torusLpNorm]
      refine Real.rpow_le_rpow (torusIntegral3_nonneg fun _ _ ↦ by positivity) ?_ (by norm_num)
      have hi1 : Integrable (fun p : Tri3 ↦ |w (toVec3 p) k| ^ (2 : ℝ)) (torusMeas L) := by
        simpa [Real.norm_eq_abs] using ((hw k).2.2.1).integrable_norm_rpow (by norm_num)
          (by norm_num)
      have hi_c : ∀ j : Fin 3, Integrable (fun p : Tri3 ↦ w (toVec3 p) j ^ 2) (torusMeas L) :=
        fun j ↦ by
          simpa [Real.norm_eq_abs, sq_abs] using
            ((hw j).2.2.1).integrable_norm_rpow (by norm_num) (by norm_num)
      have hi2 : Integrable (fun p : Tri3 ↦ |Real.sqrt (normSq3 (w (toVec3 p)))| ^ (2 : ℝ))
          (torusMeas L) := by
        have heq : (fun p : Tri3 ↦ |Real.sqrt (normSq3 (w (toVec3 p)))| ^ (2 : ℝ)) =
            fun p ↦ (w (toVec3 p) 0 ^ 2 + w (toVec3 p) 1 ^ 2) + w (toVec3 p) 2 ^ 2 := by
          funext p
          rw [abs_of_nonneg (Real.sqrt_nonneg _),
            show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
            Real.sq_sqrt (normSq3_nonneg _)]
          dsimp [normSq3, dot3]; ring
        rw [heq]; exact ((hi_c 0).add (hi_c 1)).add (hi_c 2)
      refine integral_mono hi1 hi2 fun p ↦ ?_
      dsimp only
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast,
        sq_abs, sq_abs, Real.sq_sqrt (normSq3_nonneg _)]
      dsimp [normSq3, dot3]
      fin_cases k <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        nlinarith [mul_self_nonneg (w (toVec3 p) 0),
          mul_self_nonneg (w (toVec3 p) 1), mul_self_nonneg (w (toVec3 p) 2)]
    have h2 : Real.sqrt (torusIntegral3 L (fun x ↦
          dw k 0 x ^ 2 + dw k 1 x ^ 2 + dw k 2 x ^ 2)) ≤
        Real.sqrt (torusIntegral3 L (fun x ↦ ∑ j : Fin 3, ∑ i : Fin 3, dw j i x ^ 2)) := by
      refine Real.sqrt_le_sqrt ?_
      have hi_d : ∀ j i : Fin 3, Integrable (fun p : Tri3 ↦ dw j i (toVec3 p) ^ 2) (torusMeas L) :=
        fun j i ↦ by
          simpa [Real.norm_eq_abs, sq_abs] using
            ((hw j).2.2.2.1 i).integrable_norm_rpow (by norm_num) (by norm_num)
      refine integral_mono (((hi_d k 0).add (hi_d k 1)).add (hi_d k 2))
        (integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun i _ ↦ hi_d j i) fun p ↦ ?_
      simp only [Fin.sum_univ_three]
      fin_cases k <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
        nlinarith [sq_nonneg (dw 0 0 (toVec3 p)), sq_nonneg (dw 0 1 (toVec3 p)),
          sq_nonneg (dw 0 2 (toVec3 p)), sq_nonneg (dw 1 0 (toVec3 p)),
          sq_nonneg (dw 1 1 (toVec3 p)), sq_nonneg (dw 1 2 (toVec3 p)),
          sq_nonneg (dw 2 0 (toVec3 p)), sq_nonneg (dw 2 1 (toVec3 p)),
          sq_nonneg (dw 2 2 (toVec3 p))]
    have hbd : torusLpNorm L 6 (fun x ↦ w x k) ≤ B :=
      (hk k).2.trans (add_le_add (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hL.le))
        (mul_le_mul_of_nonneg_left h2 (by norm_num)))
    have heq6 : torusLpNorm L 6 (fun x ↦ w x k) ^ 6 = torusIntegral3 L (fun x ↦ |w x k| ^ 6) := by
      dsimp [torusLpNorm]
      have h6eq : torusIntegral3 L (fun x ↦ |w x k| ^ (6 : ℝ)) =
          torusIntegral3 L (fun x ↦ |w x k| ^ 6) :=
        integral_congr_ae (Eventually.of_forall fun p ↦ by norm_cast)
      rw [h6eq, ← Real.rpow_natCast,
        ← Real.rpow_mul (torusIntegral3_nonneg fun _ _ ↦ by positivity)]
      norm_num
    rw [← heq6]
    exact pow_le_pow_left₀ (torusLpNorm_nonneg L 6 _) hbd 6
  have hI6 : torusIntegral3 L (fun x ↦ |Real.sqrt (normSq3 (w x))| ^ (6 : ℝ)) ≤
      9 * (torusIntegral3 L (fun x ↦ |w x 0| ^ 6) +
           torusIntegral3 L (fun x ↦ |w x 1| ^ 6) +
           torusIntegral3 L (fun x ↦ |w x 2| ^ 6)) := by
    have hsp : ∫ p : Tri3, 9 * ((|w (toVec3 p) 0| ^ 6 + |w (toVec3 p) 1| ^ 6) +
          |w (toVec3 p) 2| ^ 6) ∂torusMeas L =
        9 * (torusIntegral3 L (fun x ↦ |w x 0| ^ 6) +
             torusIntegral3 L (fun x ↦ |w x 1| ^ 6) +
             torusIntegral3 L (fun x ↦ |w x 2| ^ 6)) := by
      rw [integral_const_mul]
      unfold torusIntegral3
      have ha1 := integral_add ((hi_k6 0).add (hi_k6 1)) (hi_k6 2)
      have ha2 := integral_add (hi_k6 0) (hi_k6 1)
      exact congrArg (9 * ·) (ha1.trans (congrArg₂ (· + ·) ha2 rfl))
    rw [← hsp]
    exact integral_mono hi_n6 ((((hi_k6 0).add (hi_k6 1)).add (hi_k6 2)).const_mul 9)
      fun p ↦ hpt6 (toVec3 p)
  have htot : torusIntegral3 L (fun x ↦ |Real.sqrt (normSq3 (w x))| ^ (6 : ℝ)) ≤ (3 * B) ^ 6 := by
    calc torusIntegral3 L (fun x ↦ |Real.sqrt (normSq3 (w x))| ^ (6 : ℝ))
        ≤ 9 * (B ^ 6 + B ^ 6 + B ^ 6) := by linarith [hI6, hcomp_le 0, hcomp_le 1, hcomp_le 2]
      _ = 27 * B ^ 6 := by ring
      _ ≤ 729 * B ^ 6 := by nlinarith [pow_nonneg hB_nn 6]
      _ = (3 * B) ^ 6 := by ring
  have hpow := Real.rpow_le_rpow (torusIntegral3_nonneg fun _ _ ↦ by positivity) htot
    (by norm_num : (0 : ℝ) ≤ 1 / 6)
  rw [← Real.rpow_natCast (3 * B) 6, ← Real.rpow_mul (by linarith [hB_nn] : 0 ≤ 3 * B)] at hpow
  norm_num at hpow
  have h6eq : torusIntegral3 L (fun x ↦ |Real.sqrt (normSq3 (w x))| ^ (6 : ℝ)) =
      torusIntegral3 L (fun x ↦ |Real.sqrt (normSq3 (w x))| ^ (6 : ℕ)) :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ by norm_cast)
  unfold torusLpNorm
  rw [h6eq]
  exact hpow.trans_eq (by dsimp [B, torusLpNorm]; ring)

private lemma memLp_of_lintegral_lt_top {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp : 0 < p) {f : α → ℝ} (hm : AEStronglyMeasurable f μ)
    (hlt : ∫⁻ x, ‖f x‖ₑ ^ p ∂μ < ∞) : MemLp f (ENNReal.ofReal p) μ :=
  (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (p := ENNReal.ofReal p) (f := f) (μ := μ)
    (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top hm).mpr
    (by rwa [ENNReal.toReal_ofReal hp.le])

private lemma integrable_mul_of_real_holder {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p q : ℝ} (hpq : p.HolderConjugate q) {f g : α → ℝ}
    (hf : MemLp f (ENNReal.ofReal p) μ) (hg : MemLp g (ENNReal.ofReal q) μ) :
    Integrable (fun x ↦ f x * g x) μ := by
  refine ⟨hf.aestronglyMeasurable.mul hg.aestronglyMeasurable, ?_⟩
  change ∫⁻ x, ‖f x * g x‖ₑ ∂μ < ∞
  simp_rw [enorm_mul]
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
    hf.aestronglyMeasurable.aemeasurable.enorm hg.aestronglyMeasurable.aemeasurable.enorm
  refine lt_of_le_of_lt h (ENNReal.mul_lt_top ?_ ?_)
  · have hlt := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (p := ENNReal.ofReal p)
      (f := f) (μ := μ) (ENNReal.ofReal_pos.mpr hpq.pos).ne' ENNReal.ofReal_ne_top
      hf.aestronglyMeasurable).mp hf
    rw [ENNReal.toReal_ofReal hpq.pos.le] at hlt
    exact ENNReal.rpow_lt_top_of_nonneg (div_nonneg zero_le_one hpq.pos.le) hlt.ne
  · have hlt := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (p := ENNReal.ofReal q)
      (f := g) (μ := μ) (ENNReal.ofReal_pos.mpr hpq.symm.pos).ne' ENNReal.ofReal_ne_top
      hg.aestronglyMeasurable).mp hg
    rw [ENNReal.toReal_ofReal hpq.symm.pos.le] at hlt
    exact ENNReal.rpow_lt_top_of_nonneg (div_nonneg zero_le_one hpq.symm.pos.le) hlt.ne

/-- **Measurable 3D Gagliardo–Nirenberg / Hölder interpolation on `𝕋³`** (NO `ContinuousOn`!):
for any `q > 3`, `r := 2 q / (q - 2)`, and any nonnegative `f ∈ L²(𝕋³) ∩ L⁶(𝕋³)`,
1. `MemLp (fun p ↦ f (toVec3 p)) (ENNReal.ofReal r) (torusMeas L)`, and
2. `‖f‖_{L^r(𝕋³)} ≤ ‖f‖_{L²(𝕋³)}^{1 - 3/q} * ‖f‖_{L⁶(𝕋³)}^{3/q}`. -/
theorem torus_gagliardo_nirenberg_interp_meas {L q : ℝ} (hq : 3 < q) {f : Vec3 → ℝ}
    (hf_nn : ∀ p ∈ torusBox L, 0 ≤ f (toVec3 p))
    (hf_l2 : MemLp (fun p ↦ f (toVec3 p)) 2 (torusMeas L))
    (hf_l6 : MemLp (fun p ↦ f (toVec3 p)) 6 (torusMeas L)) :
    let r := 2 * q / (q - 2)
    MemLp (fun p ↦ f (toVec3 p)) (ENNReal.ofReal r) (torusMeas L) ∧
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
  have hm1 : MemLp (fun p : Tri3 ↦ f (toVec3 p) ^ (r * (1 - 3 / q)))
      (ENNReal.ofReal p₁) (torusMeas L) := by
    have hpow1 : ∀ x : ℝ, 0 ≤ x → (x ^ (r * (1 - 3 / q))) ^ p₁ = x ^ (2 : ℝ) := fun x hx ↦ by
      rw [← Real.rpow_mul hx]; congr 1; dsimp [p₁]; field_simp [hr_pos.ne', h1θ_pos.ne']
    have hae : ∀ᵐ p : Tri3 ∂torusMeas L,
        ‖f (toVec3 p) ^ (r * (1 - 3 / q))‖ₑ ^ p₁ = ‖f (toVec3 p)‖ₑ ^ (2 : ℝ) := by
      filter_upwards [ae_mem_torusBox L] with p hp
      rw [Real.enorm_eq_ofReal (Real.rpow_nonneg (hf_nn p hp) _),
        Real.enorm_eq_ofReal (hf_nn p hp),
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hf_nn p hp) _) hp₁₂.pos.le,
        ENNReal.ofReal_rpow_of_nonneg (hf_nn p hp) (by norm_num), hpow1 _ (hf_nn p hp)]
    rw [memLp_iff,
      eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by simp [hp₁₂.pos]) ENNReal.ofReal_ne_top
        (hf_l2.aestronglyMeasurable.aemeasurable.pow_const _).aestronglyMeasurable,
      ENNReal.toReal_ofReal hp₁₂.pos.le, lintegral_congr_ae hae]
    have h := hf_l2.eLpNorm_lt_top
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) ENNReal.ofReal_ne_top
        hf_l2.aestronglyMeasurable,
      ENNReal.toReal_ofReal (by norm_num)] at h
    exact h
  have hm2 : MemLp (fun p : Tri3 ↦ f (toVec3 p) ^ (r * (3 / q)))
      (ENNReal.ofReal p₂) (torusMeas L) := by
    have hpow2 : ∀ x : ℝ, 0 ≤ x → (x ^ (r * (3 / q))) ^ p₂ = x ^ (6 : ℝ) := fun x hx ↦ by
      rw [← Real.rpow_mul hx]; congr 1; dsimp [p₂]; field_simp [hr_pos.ne', hθ_pos.ne']
    have hae : ∀ᵐ p : Tri3 ∂torusMeas L,
        ‖f (toVec3 p) ^ (r * (3 / q))‖ₑ ^ p₂ = ‖f (toVec3 p)‖ₑ ^ (6 : ℝ) := by
      filter_upwards [ae_mem_torusBox L] with p hp
      rw [Real.enorm_eq_ofReal (Real.rpow_nonneg (hf_nn p hp) _),
        Real.enorm_eq_ofReal (hf_nn p hp),
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hf_nn p hp) _) hp₁₂.symm.pos.le,
        ENNReal.ofReal_rpow_of_nonneg (hf_nn p hp) (by norm_num), hpow2 _ (hf_nn p hp)]
    rw [memLp_iff,
      eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by simp [hp₁₂.symm.pos])
        ENNReal.ofReal_ne_top
        (hf_l6.aestronglyMeasurable.aemeasurable.pow_const _).aestronglyMeasurable,
      ENNReal.toReal_ofReal hp₁₂.symm.pos.le, lintegral_congr_ae hae]
    have h := hf_l6.eLpNorm_lt_top
    rw [show (6 : ℝ≥0∞) = ENNReal.ofReal 6 by norm_num,
      eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) ENNReal.ofReal_ne_top
        hf_l6.aestronglyMeasurable,
      ENNReal.toReal_ofReal (by norm_num)] at h
    exact h
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hp₁₂
    (by filter_upwards [ae_mem_torusBox L] with p hp
        exact Real.rpow_nonneg (hf_nn p hp) _)
    (by filter_upwards [ae_mem_torusBox L] with p hp
        exact Real.rpow_nonneg (hf_nn p hp) _) hm1 hm2
  have hprod_int : Integrable (fun p : Tri3 ↦ |f (toVec3 p)| ^ r) (torusMeas L) := by
    have hi := integrable_mul_of_real_holder hp₁₂ hm1 hm2
    refine hi.congr ?_
    filter_upwards [ae_mem_torusBox L] with p hp
    rw [abs_of_nonneg (hf_nn p hp), ← Real.rpow_add_of_nonneg (hf_nn p hp)
      (mul_nonneg hr_pos.le h1θ_pos.le) (mul_nonneg hr_pos.le hθ_pos.le)]
    congr 1; ring
  have hmem_r : MemLp (fun p : Tri3 ↦ f (toVec3 p)) (ENNReal.ofReal r) (torusMeas L) := by
    rw [memLp_iff,
      eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by simp [hr_pos]) ENNReal.ofReal_ne_top
        hf_l2.aestronglyMeasurable,
      ENNReal.toReal_ofReal hr_pos.le]
    have hl : ∫⁻ p : Tri3, ‖f (toVec3 p)‖ₑ ^ r ∂torusMeas L =
        ENNReal.ofReal (∫ p : Tri3, |f (toVec3 p)| ^ r ∂torusMeas L) := by
      rw [ofReal_integral_eq_lintegral_ofReal hprod_int
        (Eventually.of_forall fun _ ↦ by positivity)]
      congr 1; funext p
      rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr_pos.le]
    exact hl.symm ▸ ENNReal.ofReal_lt_top
  refine ⟨hmem_r, ?_⟩
  have hI_eq : torusIntegral3 L (fun x ↦ |f x| ^ r) ≤
      torusIntegral3 L (fun x ↦ |f x| ^ (2 : ℝ)) ^ (1 / p₁) *
      torusIntegral3 L (fun x ↦ |f x| ^ (6 : ℝ)) ^ (1 / p₂) := by
    have hpow1 : ∀ x : ℝ, 0 ≤ x → (x ^ (r * (1 - 3 / q))) ^ p₁ = |x| ^ (2 : ℝ) := fun x hx ↦ by
      rw [abs_of_nonneg hx, ← Real.rpow_mul hx]; congr 1; dsimp [p₁]
      field_simp [hr_pos.ne', h1θ_pos.ne']
    have hpow2 : ∀ x : ℝ, 0 ≤ x → (x ^ (r * (3 / q))) ^ p₂ = |x| ^ (6 : ℝ) := fun x hx ↦ by
      rw [abs_of_nonneg hx, ← Real.rpow_mul hx]; congr 1; dsimp [p₂]
      field_simp [hr_pos.ne', hθ_pos.ne']
    rw [show torusIntegral3 L (fun x ↦ |f x| ^ r) =
        torusIntegral3 L (fun x ↦ f x ^ (r * (1 - 3 / q)) * f x ^ (r * (3 / q))) by
      refine integral_congr_ae ?_
      filter_upwards [ae_mem_torusBox L] with p hp
      rw [abs_of_nonneg (hf_nn p hp), ← Real.rpow_add_of_nonneg (hf_nn p hp)
        (mul_nonneg hr_pos.le h1θ_pos.le) (mul_nonneg hr_pos.le hθ_pos.le)]
      congr 1; ring]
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

/-! #### 6C: Weak Trilinear Convection Bounds & Ladyzhenskaya–Prodi–Serrin Uniqueness -/

/-- Weak 3D Navier–Stokes trilinear convection form
`b(a, u, v) = ∫_{𝕋³} ((a · ∇) u) · v dx = ∫_{𝕋³} ∑_{k,i} a_i (∂_i u_k) v_k dx`. -/
noncomputable def trilinearConvect3 (L : ℝ) (a : Vec3 → Vec3)
    (du : Fin 3 → Fin 3 → Vec3 → ℝ) (b : Vec3 → Vec3) : ℝ :=
  torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, a x i * du k i x * b x k)

/-- Pointwise Cauchy–Schwarz bound on the trilinear integrand:
`|∑_{k,i} a_i du_{k,i} b_k| ≤ ‖a‖ · ‖du‖_F · ‖b‖`. -/
lemma abs_trilinear_pointwise_le (a : Vec3) (du : Fin 3 → Fin 3 → ℝ) (b : Vec3) :
    |∑ k : Fin 3, ∑ i : Fin 3, a i * du k i * b k| ≤
      Real.sqrt (normSq3 a) * Real.sqrt (∑ k : Fin 3, ∑ i : Fin 3, du k i ^ 2) *
        Real.sqrt (normSq3 b) := by
  let cv : Vec3 := fun k ↦ a 0 * du k 0 + a 1 * du k 1 + a 2 * du k 2
  have heq : ∑ k : Fin 3, ∑ i : Fin 3, a i * du k i * b k = dot3 cv b := by
    simp only [Fin.sum_univ_three, dot3, cv]; ring
  rw [heq]
  have hcs := abs_dot3_le_sqrt_mul_sqrt cv b
  have hrow : ∀ k : Fin 3,
      cv k ^ 2 ≤ (du k 0 ^ 2 + du k 1 ^ 2 + du k 2 ^ 2) * normSq3 a := fun k ↦ by
    dsimp [cv, normSq3, dot3]
    nlinarith [sq_nonneg (a 0 * du k 1 - a 1 * du k 0),
      sq_nonneg (a 0 * du k 2 - a 2 * du k 0),
      sq_nonneg (a 1 * du k 2 - a 2 * du k 1)]
  have hcv : normSq3 cv ≤ (∑ k : Fin 3, ∑ i : Fin 3, du k i ^ 2) * normSq3 a := by
    have hs : normSq3 cv = cv 0 ^ 2 + cv 1 ^ 2 + cv 2 ^ 2 := by
      dsimp [normSq3, dot3]; ring
    rw [hs]; simp only [Fin.sum_univ_three]
    linarith [hrow 0, hrow 1, hrow 2]
  have hsq := Real.sqrt_le_sqrt hcv
  have hdn : 0 ≤ ∑ k : Fin 3, ∑ i : Fin 3, du k i ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [Real.sqrt_mul hdn (normSq3 a)] at hsq
  calc |dot3 cv b|
      ≤ Real.sqrt (normSq3 cv) * Real.sqrt (normSq3 b) := hcs
    _ ≤ (Real.sqrt (∑ k : Fin 3, ∑ i : Fin 3, du k i ^ 2) * Real.sqrt (normSq3 a)) *
          Real.sqrt (normSq3 b) := mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg _)
    _ = _ := by ring

/-- Helper: integrability of `f²` implies `IntegrableOn f² (Ioc 0 T)` from `IntegrableOn f^p`
for any `p > 2` and finite interval `(0, T]`. -/
lemma integrableOn_sq_of_integrableOn_rpow {f : ℝ → ℝ} {p T : ℝ}
    (_hT : 0 ≤ T) (hp : 2 < p) (hf_nn : ∀ s ∈ Ioc 0 T, 0 ≤ f s)
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioc 0 T)))
    (hf_int : IntegrableOn (fun s ↦ f s ^ p) (Ioc 0 T) volume) :
    IntegrableOn (fun s ↦ f s ^ 2) (Ioc 0 T) volume := by
  have hdom : IntegrableOn (fun s ↦ (1 : ℝ) + f s ^ p) (Ioc 0 T) volume :=
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).add hf_int
  refine hdom.mono' (hf_meas.pow 2) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hnn : 0 ≤ f s := hf_nn s hs
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  by_cases h1 : f s ≤ 1
  · have hsq1 : f s ^ 2 ≤ 1 := by nlinarith
    linarith [Real.rpow_nonneg hnn p]
  · have hgt : 1 ≤ f s := le_of_not_ge h1
    have hle : f s ^ 2 ≤ f s ^ p := by
      rw [show f s ^ 2 = f s ^ (2 : ℝ) by norm_cast]
      exact Real.rpow_le_rpow_of_exponent_le hgt hp.le
    linarith

/-- Explicit constant `C₀(q)` in the 3D Prodi–Serrin trilinear/enstrophy bound. -/
noncomputable def prodiSerrinC0 (q : ℝ) : ℝ :=
  (2 : ℝ) ^ (1 - (q + 3) / (2 * q)) * (12 : ℝ) ^ (3 / q)

/-- Explicit constant `C₁(L, ν, q)` multiplying `‖v‖_{L^q}² E` on `𝕋³`. -/
noncomputable def prodiSerrinC1 (L ν q : ℝ) : ℝ :=
  2 * (3 / L) ^ (6 / q) / ν

/-- Explicit constant `C₂(ν, q)` multiplying `‖v‖_{L^q}^p E` on `𝕋³`. -/
noncomputable def prodiSerrinC2 (ν q : ℝ) : ℝ :=
  let θ := (q + 3) / (2 * q)
  let p := 2 * q / (q - 3)
  (1 - θ) * (prodiSerrinC0 q * (θ / (ν / 4)) ^ θ) ^ p

/-- **Prodi–Serrin Weak Trilinear Estimate on `𝕋³` (`3 < q < ∞`, `2/p + 3/q = 1`)**:
for ANY `w ∈ MemPeriodicW12Vec L w dw` and ANY `v ∈ L^q(𝕋³)` (NO continuity on `w, dw, v`!):
1. The integrand `∑_{k,i} w_i (dw_{k,i}) v_k` is `Integrable` on `torusMeas L`.
2. **`|b(w, w, v)| ≤ (ν / 2) * ∫ |dw|² + (C₁ U_q² + C₂ U_q^p) * (½ ∫ ‖w‖²)`**
   with `U_q = ‖v‖_{L^q(𝕋³)}`!
See [prodi1959], p. 175, and [serrin1962], Section 2.
Adapted; differs from [prodi1959] in formalization scope. -/
@[main_result, cite prodi1959 "p. 175 (weak trilinear estimate in W^{1,2} x L^q)"
  (relation := adapted)]
theorem prodi_serrin_trilinear_bound_w12 {L ν q : ℝ} (hL : 0 < L) (hν : 0 < ν) (hq : 3 < q)
    {w v : Vec3 → Vec3} {dw : Fin 3 → Fin 3 → Vec3 → ℝ}
    (hw : MemPeriodicW12Vec L w dw)
    (hw_meas : ∀ k : Fin 3, Measurable (fun x ↦ w x k))
    (hdw_meas : ∀ k i : Fin 3, Measurable (dw k i))
    (hv_meas : ∀ k : Fin 3, Measurable (fun x ↦ v x k))
    (hv_lp : MemLp (fun p ↦ Real.sqrt (normSq3 (v (toVec3 p))))
      (ENNReal.ofReal q) (torusMeas L)) :
    let p := 2 * q / (q - 3)
    let U := torusLpNorm L q (fun x ↦ Real.sqrt (normSq3 (v x)))
    let E := (1 / 2 : ℝ) * torusIntegral3 L (fun x ↦ normSq3 (w x))
    let D := torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dw k i x ^ 2)
    Integrable (fun r : Tri3 ↦
      ∑ k : Fin 3, ∑ i : Fin 3, w (toVec3 r) i * dw k i (toVec3 r) * v (toVec3 r) k)
      (torusMeas L) ∧
    |trilinearConvect3 L w dw v| ≤
      (ν / 2) * D + (prodiSerrinC1 L ν q * U ^ 2 + prodiSerrinC2 ν q * U ^ p) * E := by
  intro p U E D
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q - 1 := by linarith
  have hq2 : 0 < q - 2 := by linarith
  have hq3 : 0 < q - 3 := by linarith
  have h3q_pos : 0 < 3 / q := div_pos (by norm_num) hq0
  have h3q_lt1 : 3 / q < 1 := (div_lt_one hq0).mpr hq
  let r : ℝ := 2 * q / (q - 2)
  let θ : ℝ := (q + 3) / (2 * q)
  have hr_pos : 0 < r := div_pos (by linarith) hq2
  have hθ_pos : 0 < θ := by dsimp [θ]; positivity
  -- L² and L⁶ membership of ‖w‖
  have hm_wn : Measurable (fun x : Vec3 ↦ Real.sqrt (normSq3 (w x))) :=
    Real.continuous_sqrt.measurable.comp (by
      unfold normSq3 dot3
      exact (((hw_meas 0).mul (hw_meas 0)).add ((hw_meas 1).mul (hw_meas 1))).add
        ((hw_meas 2).mul (hw_meas 2)))
  have hw_l2 : MemLp (fun q : Tri3 ↦ Real.sqrt (normSq3 (w (toVec3 q)))) 2 (torusMeas L) := by
    have hi_k : ∀ k : Fin 3, Integrable (fun q : Tri3 ↦ w (toVec3 q) k ^ 2) (torusMeas L) :=
      fun k ↦ by
        simpa [Real.norm_eq_abs, sq_abs] using
          ((hw k).2.2.1).integrable_norm_rpow (by norm_num) (by norm_num)
    have heq : (fun q : Tri3 ↦ |Real.sqrt (normSq3 (w (toVec3 q)))| ^ (2 : ℝ)) =
        fun q ↦ (w (toVec3 q) 0 ^ 2 + w (toVec3 q) 1 ^ 2) + w (toVec3 q) 2 ^ 2 := by
      funext q
      rw [abs_of_nonneg (Real.sqrt_nonneg _), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, Real.sq_sqrt (normSq3_nonneg _)]
      dsimp [normSq3, dot3]; ring
    have hi : Integrable (fun q : Tri3 ↦ |Real.sqrt (normSq3 (w (toVec3 q)))| ^ (2 : ℝ))
        (torusMeas L) := heq ▸ ((hi_k 0).add (hi_k 1)).add (hi_k 2)
    have hl : ∫⁻ q : Tri3, ‖Real.sqrt (normSq3 (w (toVec3 q)))‖ₑ ^ (2 : ℝ) ∂torusMeas L =
        ENNReal.ofReal (∫ q : Tri3, |Real.sqrt (normSq3 (w (toVec3 q)))| ^ (2 : ℝ)
          ∂torusMeas L) := by
      rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ ↦ by positivity)]
      congr 1; funext q
      rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
    simpa only [show ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) by norm_num] using
      memLp_of_lintegral_lt_top (f := fun q : Tri3 ↦ Real.sqrt (normSq3 (w (toVec3 q))))
        (by norm_num : (0 : ℝ) < 2)
        (hm_wn.comp continuous_toVec3.measurable).aestronglyMeasurable
        (hl.symm ▸ ENNReal.ofReal_lt_top)
  have hsob_all := torus_sobolev_l6_w12_vec hL hw hw_meas hdw_meas
  have hgn_all := torus_gagliardo_nirenberg_interp_meas hq
    (f := fun x ↦ Real.sqrt (normSq3 (w x))) (fun _ _ ↦ Real.sqrt_nonneg _) hw_l2 hsob_all.1
  have hm_dw : Measurable (fun x : Vec3 ↦
      Real.sqrt (∑ k : Fin 3, ∑ i : Fin 3, dw k i x ^ 2)) :=
    Real.continuous_sqrt.measurable.comp
      (Finset.measurable_sum _ fun k _ ↦
        Finset.measurable_sum _ fun i _ ↦ (hdw_meas k i).pow_const 2)
  have hdw_l2 : MemLp (fun q : Tri3 ↦
      Real.sqrt (∑ k : Fin 3, ∑ i : Fin 3, dw k i (toVec3 q) ^ 2)) 2 (torusMeas L) := by
    have hi_d : ∀ k i : Fin 3, Integrable (fun q : Tri3 ↦ dw k i (toVec3 q) ^ 2) (torusMeas L) :=
      fun k i ↦ by
        simpa [Real.norm_eq_abs, sq_abs] using
          ((hw k).2.2.2.1 i).integrable_norm_rpow (by norm_num) (by norm_num)
    have hi_s : Integrable (fun q : Tri3 ↦ ∑ k : Fin 3, ∑ i : Fin 3, dw k i (toVec3 q) ^ 2)
        (torusMeas L) :=
      integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun i _ ↦ hi_d k i
    have hl : ∫⁻ q : Tri3, ‖Real.sqrt (∑ k : Fin 3, ∑ i : Fin 3, dw k i (toVec3 q) ^ 2)‖ₑ ^
          (2 : ℝ) ∂torusMeas L =
        ENNReal.ofReal (∫ q : Tri3, ∑ k : Fin 3, ∑ i : Fin 3, dw k i (toVec3 q) ^ 2
          ∂torusMeas L) := by
      rw [ofReal_integral_eq_lintegral_ofReal hi_s (Eventually.of_forall fun _ ↦
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      congr 1; funext q
      rw [Real.enorm_eq_ofReal (Real.sqrt_nonneg _),
        ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num),
        show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    simpa only [show ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) by norm_num] using
      memLp_of_lintegral_lt_top
        (f := fun q : Tri3 ↦ Real.sqrt (∑ k : Fin 3, ∑ i : Fin 3, dw k i (toVec3 q) ^ 2))
        (by norm_num : (0 : ℝ) < 2)
        (hm_dw.comp continuous_toVec3.measurable).aestronglyMeasurable
        (hl.symm ▸ ENNReal.ofReal_lt_top)
  have hq_conj : q.HolderConjugate (q / (q - 1)) :=
    Real.holderConjugate_iff.mpr
      ⟨by linarith, by field_simp [hq0.ne', hq1.ne']; ring⟩
  have hr_conj : (2 * (q - 1) / (q - 2)).HolderConjugate (2 * (q - 1) / q) :=
    Real.holderConjugate_iff.mpr
      ⟨(one_lt_div hq2).mpr (by linarith), by field_simp [hq0.ne', hq1.ne', hq2.ne']; ring⟩
  have hm_w_p : MemLp (fun q' : Tri3 ↦ Real.sqrt (normSq3 (w (toVec3 q'))) ^ (q / (q - 1)))
      (ENNReal.ofReal (2 * (q - 1) / (q - 2))) (torusMeas L) := by
    have hpow : ∀ x : ℝ, 0 ≤ x →
        (x ^ (q / (q - 1))) ^ (2 * (q - 1) / (q - 2)) = x ^ r := fun x hx ↦ by
      rw [← Real.rpow_mul hx]; congr 1; dsimp [r]; field_simp [hq0.ne', hq1.ne', hq2.ne']
    have hl_eq : ∫⁻ q' : Tri3,
          ‖Real.sqrt (normSq3 (w (toVec3 q'))) ^ (q / (q - 1))‖ₑ ^ (2 * (q - 1) / (q - 2))
          ∂torusMeas L =
        ∫⁻ q' : Tri3, ‖Real.sqrt (normSq3 (w (toVec3 q')))‖ₑ ^ r ∂torusMeas L := by
      refine lintegral_congr fun q' ↦ ?_
      rw [Real.enorm_eq_ofReal (Real.rpow_nonneg (Real.sqrt_nonneg _) _),
        Real.enorm_eq_ofReal (Real.sqrt_nonneg _),
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _) hr_conj.pos.le,
        ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) hr_pos.le, hpow _ (Real.sqrt_nonneg _)]
    have hlt : ∫⁻ q' : Tri3, ‖Real.sqrt (normSq3 (w (toVec3 q')))‖ₑ ^ r ∂torusMeas L < ∞ := by
      have h := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (p := ENNReal.ofReal r)
        (f := fun q' : Tri3 ↦ Real.sqrt (normSq3 (w (toVec3 q')))) (μ := torusMeas L)
        (ENNReal.ofReal_pos.mpr hr_pos).ne' ENNReal.ofReal_ne_top
        (hm_wn.comp continuous_toVec3.measurable).aestronglyMeasurable).mp hgn_all.1
      rwa [ENNReal.toReal_ofReal hr_pos.le] at h
    exact memLp_of_lintegral_lt_top hr_conj.pos
      ((hm_wn.comp continuous_toVec3.measurable).pow_const _).aestronglyMeasurable
      (hl_eq.symm ▸ hlt)
  have hm_dw_p : MemLp (fun q' : Tri3 ↦
        Real.sqrt (∑ k : Fin 3, ∑ i : Fin 3, dw k i (toVec3 q') ^ 2) ^ (q / (q - 1)))
      (ENNReal.ofReal (2 * (q - 1) / q)) (torusMeas L) := by
    have hpow : ∀ x : ℝ, 0 ≤ x →
        (x ^ (q / (q - 1))) ^ (2 * (q - 1) / q) = x ^ (2 : ℝ) := fun x hx ↦ by
      rw [← Real.rpow_mul hx]; congr 1; field_simp [hq0.ne', hq1.ne']
    have hl_eq : ∫⁻ q' : Tri3,
          ‖Real.sqrt (∑ k : Fin 3, ∑ i : Fin 3, dw k i (toVec3 q') ^ 2) ^ (q / (q - 1))‖ₑ ^
            (2 * (q - 1) / q) ∂torusMeas L =
        ∫⁻ q' : Tri3,
          ‖Real.sqrt (∑ k : Fin 3, ∑ i : Fin 3, dw k i (toVec3 q') ^ 2)‖ₑ ^ (2 : ℝ)
          ∂torusMeas L := by
      refine lintegral_congr fun q' ↦ ?_
      rw [Real.enorm_eq_ofReal (Real.rpow_nonneg (Real.sqrt_nonneg _) _),
        Real.enorm_eq_ofReal (Real.sqrt_nonneg _),
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
          hr_conj.symm.pos.le,
        ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num),
        hpow _ (Real.sqrt_nonneg _)]
    have hlt : ∫⁻ q' : Tri3,
          ‖Real.sqrt (∑ k : Fin 3, ∑ i : Fin 3, dw k i (toVec3 q') ^ 2)‖ₑ ^ (2 : ℝ)
          ∂torusMeas L < ∞ := by
      have h := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (p := (2 : ℝ≥0∞))
        (f := fun q' : Tri3 ↦ Real.sqrt (∑ k : Fin 3, ∑ i : Fin 3, dw k i (toVec3 q') ^ 2))
        (μ := torusMeas L) (by norm_num) (by norm_num)
        (hm_dw.comp continuous_toVec3.measurable).aestronglyMeasurable).mp hdw_l2
      simpa using h
    exact memLp_of_lintegral_lt_top hr_conj.symm.pos
      ((hm_dw.comp continuous_toVec3.measurable).pow_const _).aestronglyMeasurable
      (hl_eq.symm ▸ hlt)
  have hm_prod_q' : MemLp (fun q' : Tri3 ↦
        Real.sqrt (normSq3 (w (toVec3 q'))) *
        Real.sqrt (∑ k : Fin 3, ∑ i : Fin 3, dw k i (toVec3 q') ^ 2))
      (ENNReal.ofReal (q / (q - 1))) (torusMeas L) := by
    have hi_p := integrable_mul_of_real_holder hr_conj hm_w_p hm_dw_p
    have hl : ∫⁻ q' : Tri3, ‖Real.sqrt (normSq3 (w (toVec3 q'))) *
          Real.sqrt (∑ k : Fin 3, ∑ i : Fin 3, dw k i (toVec3 q') ^ 2)‖ₑ ^ (q / (q - 1))
          ∂torusMeas L =
        ENNReal.ofReal (∫ q' : Tri3,
          Real.sqrt (normSq3 (w (toVec3 q'))) ^ (q / (q - 1)) *
          Real.sqrt (∑ k : Fin 3, ∑ i : Fin 3, dw k i (toVec3 q') ^ 2) ^ (q / (q - 1))
          ∂torusMeas L) := by
      rw [ofReal_integral_eq_lintegral_ofReal hi_p (Eventually.of_forall fun _ ↦ by positivity)]
      congr 1; funext q'
      rw [Real.enorm_eq_ofReal (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)),
        ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
          (div_pos hq0 hq1).le,
        Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)]
    exact memLp_of_lintegral_lt_top (div_pos hq0 hq1)
      (((hm_wn.comp continuous_toVec3.measurable).mul
        (hm_dw.comp continuous_toVec3.measurable)).aestronglyMeasurable)
      (hl.symm ▸ ENNReal.ofReal_lt_top)
  have hi_dom : Integrable (fun q' : Tri3 ↦
      Real.sqrt (normSq3 (v (toVec3 q'))) *
      (Real.sqrt (normSq3 (w (toVec3 q'))) *
        Real.sqrt (∑ k : Fin 3, ∑ i : Fin 3, dw k i (toVec3 q') ^ 2))) (torusMeas L) :=
    integrable_mul_of_real_holder hq_conj hv_lp hm_prod_q'
  have hm_tri : AEStronglyMeasurable (fun q' : Tri3 ↦
      ∑ k : Fin 3, ∑ i : Fin 3, w (toVec3 q') i * dw k i (toVec3 q') * v (toVec3 q') k)
      (torusMeas L) :=
    (Finset.measurable_sum _ fun k _ ↦ Finset.measurable_sum _ fun i _ ↦
      (((hw_meas i).comp continuous_toVec3.measurable).mul
        ((hdw_meas k i).comp continuous_toVec3.measurable)).mul
        ((hv_meas k).comp continuous_toVec3.measurable)).aestronglyMeasurable
  have hi_tri : Integrable (fun q' : Tri3 ↦
      ∑ k : Fin 3, ∑ i : Fin 3, w (toVec3 q') i * dw k i (toVec3 q') * v (toVec3 q') k)
      (torusMeas L) :=
    hi_dom.mono' hm_tri (Eventually.of_forall fun q' ↦ by
      rw [Real.norm_eq_abs]
      have h := abs_trilinear_pointwise_le (w (toVec3 q')) (fun k i ↦ dw k i (toVec3 q'))
        (v (toVec3 q'))
      linarith)
  refine ⟨hi_tri, ?_⟩
  have h1 : |trilinearConvect3 L w dw v| ≤
      torusIntegral3 L (fun x ↦ Real.sqrt (normSq3 (v x)) *
        (Real.sqrt (normSq3 (w x)) * Real.sqrt (∑ k : Fin 3, ∑ i : Fin 3, dw k i x ^ 2))) := by
    calc |trilinearConvect3 L w dw v|
        ≤ ∫ q' : Tri3, |∑ k : Fin 3, ∑ i : Fin 3,
            w (toVec3 q') i * dw k i (toVec3 q') * v (toVec3 q') k| ∂torusMeas L :=
          abs_integral_le_integral_abs
      _ ≤ torusIntegral3 L (fun x ↦ Real.sqrt (normSq3 (v x)) *
            (Real.sqrt (normSq3 (w x)) * Real.sqrt (∑ k : Fin 3, ∑ i : Fin 3, dw k i x ^ 2))) :=
          integral_mono hi_tri.abs hi_dom fun q' ↦ by
            have h := abs_trilinear_pointwise_le (w (toVec3 q')) (fun k i ↦ dw k i (toVec3 q'))
              (v (toVec3 q'))
            linarith
  have h2 := integral_mul_le_Lp_mul_Lq_of_nonneg hq_conj
    (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
    (Eventually.of_forall fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    hv_lp hm_prod_q'
  have h3 := integral_mul_le_Lp_mul_Lq_of_nonneg hr_conj
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (Real.sqrt_nonneg _) _)
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (Real.sqrt_nonneg _) _)
    hm_w_p hm_dw_p
  have hD_nn : 0 ≤ D := torusIntegral3_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hE_nn : 0 ≤ E := mul_nonneg (by norm_num) (torusIntegral3_nonneg fun _ _ ↦ normSq3_nonneg _)
  have hU_nn : 0 ≤ U := torusLpNorm_nonneg L q _
  have hIr_nn : 0 ≤ torusIntegral3 L (fun x ↦ |Real.sqrt (normSq3 (w x))| ^ r) :=
    torusIntegral3_nonneg fun _ _ ↦ by positivity
  have h3' : torusIntegral3 L (fun x ↦
        (Real.sqrt (normSq3 (w x)) *
          Real.sqrt (∑ k : Fin 3, ∑ i : Fin 3, dw k i x ^ 2)) ^ (q / (q - 1))) ≤
      torusIntegral3 L (fun x ↦ |Real.sqrt (normSq3 (w x))| ^ r) ^
        (1 / (2 * (q - 1) / (q - 2))) *
      D ^ (1 / (2 * (q - 1) / q)) := by
    have hprod_eq : torusIntegral3 L (fun x ↦
          (Real.sqrt (normSq3 (w x)) *
            Real.sqrt (∑ k : Fin 3, ∑ i : Fin 3, dw k i x ^ 2)) ^ (q / (q - 1))) =
        torusIntegral3 L (fun x ↦
          Real.sqrt (normSq3 (w x)) ^ (q / (q - 1)) *
          Real.sqrt (∑ k : Fin 3, ∑ i : Fin 3, dw k i x ^ 2) ^ (q / (q - 1))) :=
      integral_congr_ae (Eventually.of_forall fun _ ↦
        Real.mul_rpow (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    rw [hprod_eq]
    refine h3.trans_eq ?_
    congr 2
    · exact integral_congr_ae (Eventually.of_forall fun q' ↦ by
        dsimp only
        rw [abs_of_nonneg (Real.sqrt_nonneg _), ← Real.rpow_mul (Real.sqrt_nonneg _)]
        congr 1; dsimp [r]; field_simp [hq0.ne', hq1.ne', hq2.ne'])
    · congr 1; funext x
      rw [← Real.rpow_mul (Real.sqrt_nonneg _),
        show q / (q - 1) * (2 * (q - 1) / q) = (2 : ℕ) by
          push_cast; field_simp [hq0.ne', hq1.ne'], Real.rpow_natCast,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hraise := Real.rpow_le_rpow
    (torusIntegral3_nonneg fun _ _ ↦ Real.rpow_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) _)
    h3' (div_pos hq1 hq0).le
  rw [Real.mul_rpow (Real.rpow_nonneg hIr_nn _) (Real.rpow_nonneg hD_nn _),
      ← Real.rpow_mul hIr_nn, ← Real.rpow_mul hD_nn,
      show 1 / (2 * (q - 1) / (q - 2)) * ((q - 1) / q) = 1 / r by
        dsimp [r]; field_simp [hq0.ne', hq1.ne', hq2.ne'],
      show 1 / (2 * (q - 1) / q) * ((q - 1) / q) = 1 / 2 by
        field_simp [hq0.ne', hq1.ne'],
      ← Real.sqrt_eq_rpow] at hraise
  have hU_eq : torusIntegral3 L (fun x ↦ Real.sqrt (normSq3 (v x)) ^ q) ^ (1 / q) = U := by
    dsimp [U, torusLpNorm]; congr 2; funext x; rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  have htr_le : |trilinearConvect3 L w dw v| ≤
      U * torusLpNorm L r (fun x ↦ Real.sqrt (normSq3 (w x))) * Real.sqrt D := by
    have h2_rw : torusIntegral3 L (fun x ↦ Real.sqrt (normSq3 (v x)) *
          (Real.sqrt (normSq3 (w x)) * Real.sqrt (∑ k : Fin 3, ∑ i : Fin 3, dw k i x ^ 2))) ≤
        U * (torusIntegral3 L (fun x ↦
          (Real.sqrt (normSq3 (w x)) *
            Real.sqrt (∑ k : Fin 3, ∑ i : Fin 3, dw k i x ^ 2)) ^ (q / (q - 1)))) ^
          ((q - 1) / q) := by
      have hexp : 1 / (q / (q - 1)) = (q - 1) / q := by field_simp [hq0.ne', hq1.ne']
      rw [hexp] at h2
      rw [← hU_eq]
      exact h2
    have h2' := h2_rw.trans (mul_le_mul_of_nonneg_left hraise hU_nn)
    exact h1.trans (h2'.trans_eq (by dsimp [torusLpNorm]; ring))
  -- Combine Gagliardo–Nirenberg + Sobolev W^{1,2} ↪ L⁶ + AM–GM + Young absorption
  set n2 : ℝ := torusLpNorm L 2 (fun x ↦ Real.sqrt (normSq3 (w x)))
  set sD : ℝ := Real.sqrt D
  have hn2_eq : n2 = Real.sqrt (2 * E) := by
    dsimp [n2, torusLpNorm, E]; rw [← Real.sqrt_eq_rpow]; congr 1
    have : (2 : ℝ) * ((1 / 2 : ℝ) * torusIntegral3 L (fun x ↦ normSq3 (w x))) =
        torusIntegral3 L (fun x ↦ normSq3 (w x)) := by ring
    rw [this]; congr 1; funext x
    rw [abs_of_nonneg (Real.sqrt_nonneg _), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, Real.sq_sqrt (normSq3_nonneg _)]
  have hn2_nn : 0 ≤ n2 := by rw [hn2_eq]; exact Real.sqrt_nonneg _
  have hsubadd : (3 * L⁻¹ * n2 + 12 * sD) ^ (3 / q) ≤
      (3 * L⁻¹ * n2) ^ (3 / q) + (12 * sD) ^ (3 / q) := by
    set a := 3 * L⁻¹ * n2; set b := 12 * sD
    have ha : 0 ≤ a := mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr hL.le)) hn2_nn
    have hb : 0 ≤ b := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    by_cases h0 : a + b = 0
    · have ha0 : a = 0 := by linarith
      have hb0 : b = 0 := by linarith
      rw [ha0, hb0, add_zero, Real.zero_rpow h3q_pos.ne']; norm_num
    · have hs : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h0)
      have hle : ∀ {x : ℝ}, 0 ≤ x → x ≤ a + b → x / (a + b) ≤ (x / (a + b)) ^ (3 / q) :=
        fun {x} hx hxs ↦ by
          by_cases hx0 : x = 0
          · rw [hx0, zero_div, Real.zero_rpow h3q_pos.ne']
          · have hxp : 0 < x / (a + b) := div_pos (lt_of_le_of_ne hx (Ne.symm hx0)) hs
            calc x / (a + b) = (x / (a + b)) ^ (1 : ℝ) := (Real.rpow_one _).symm
              _ ≤ (x / (a + b)) ^ (3 / q) :=
                  Real.rpow_le_rpow_of_exponent_ge hxp ((div_le_one hs).mpr hxs) h3q_lt1.le
      have h1s : 1 ≤ (a / (a + b)) ^ (3 / q) + (b / (a + b)) ^ (3 / q) := by
        have hsum : a / (a + b) + b / (a + b) = 1 := by rw [← add_div, div_self hs.ne']
        linarith [hle ha (by linarith), hle hb (by linarith)]
      have hmul := mul_le_mul_of_nonneg_right h1s (Real.rpow_nonneg hs.le (3 / q))
      rwa [one_mul, add_mul, ← Real.mul_rpow (div_nonneg ha hs.le) hs.le,
        ← Real.mul_rpow (div_nonneg hb hs.le) hs.le,
        div_mul_cancel₀ _ hs.ne', div_mul_cancel₀ _ hs.ne'] at hmul
  have hcomb : |trilinearConvect3 L w dw v| ≤
      U * ((3 / L) ^ (3 / q) * n2 * sD) +
      prodiSerrinC0 q * U * E ^ (1 - θ) * D ^ θ := by
    have hgn_sob : torusLpNorm L r (fun x ↦ Real.sqrt (normSq3 (w x))) ≤
        n2 ^ (1 - 3 / q) * ((3 * L⁻¹ * n2) ^ (3 / q) + (12 * sD) ^ (3 / q)) :=
      hgn_all.2.trans (mul_le_mul_of_nonneg_left
        ((Real.rpow_le_rpow (torusLpNorm_nonneg L 6 _) hsob_all.2 h3q_pos.le).trans hsubadd)
        (Real.rpow_nonneg hn2_nn _))
    have ht1 : n2 ^ (1 - 3 / q) * (3 * L⁻¹ * n2) ^ (3 / q) = (3 / L) ^ (3 / q) * n2 := by
      rw [show 3 * L⁻¹ = 3 / L by ring,
        Real.mul_rpow (div_nonneg (by norm_num) hL.le) hn2_nn,
        ← mul_assoc, mul_comm (n2 ^ (1 - 3 / q)), mul_assoc,
        ← Real.rpow_add_of_nonneg hn2_nn (by linarith) h3q_pos.le,
        show (1 - 3 / q) + 3 / q = 1 by ring, Real.rpow_one]
    have ht2 : n2 ^ (1 - 3 / q) * (12 * sD) ^ (3 / q) * sD =
        prodiSerrinC0 q * E ^ (1 - θ) * D ^ θ := by
      have h1θ_eq : 1 - θ = (1 - 3 / q) / 2 := by dsimp [θ]; field_simp [hq0.ne']; ring
      rw [Real.mul_rpow (by norm_num) (Real.sqrt_nonneg _), hn2_eq,
        Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul hD_nn, Real.mul_rpow (by norm_num) hE_nn,
        show (1 / 2 : ℝ) * (1 - 3 / q) = 1 - θ by linarith [h1θ_eq],
        show (1 / 2 : ℝ) * (3 / q) = 3 / (2 * q) by ring]
      calc ((2 : ℝ) ^ (1 - θ) * E ^ (1 - θ)) * ((12 : ℝ) ^ (3 / q) * D ^ (3 / (2 * q))) * sD
          = ((2 : ℝ) ^ (1 - θ) * E ^ (1 - θ)) *
              ((12 : ℝ) ^ (3 / q) * D ^ (3 / (2 * q))) * D ^ (1 / 2 : ℝ) := by
            dsimp [sD]; rw [Real.sqrt_eq_rpow]
        _ = ((2 : ℝ) ^ (1 - θ) * (12 : ℝ) ^ (3 / q)) * E ^ (1 - θ) *
              (D ^ (3 / (2 * q)) * D ^ (1 / 2 : ℝ)) := by ring
        _ = prodiSerrinC0 q * E ^ (1 - θ) * D ^ θ := by
            rw [← Real.rpow_add_of_nonneg hD_nn (by positivity) (by norm_num),
              show 3 / (2 * q) + (1 / 2 : ℝ) = θ by dsimp [θ]; field_simp [hq0.ne']; ring]
            rfl
    have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgn_sob hU_nn)
      (Real.sqrt_nonneg D)
    refine htr_le.trans (hmul.trans_eq ?_)
    rw [mul_add, mul_add, add_mul, ht1]
    have h2 := congrArg (U * ·) ht2
    dsimp only [sD] at h2 ⊢
    linarith [h2]
  have hterm1 : U * ((3 / L) ^ (3 / q) * n2 * sD) ≤
      (ν / 4) * D + prodiSerrinC1 L ν q * U ^ 2 * E := by
    have hn2_sq : n2 ^ 2 = 2 * E := by rw [hn2_eq, Real.sq_sqrt (by linarith)]
    have hsD_sq : sD ^ 2 = D := Real.sq_sqrt hD_nn
    have ham := sq_nonneg (Real.sqrt (ν / 4) * sD -
      ((3 / L) ^ (3 / q) * U * n2) / (2 * Real.sqrt (ν / 4)))
    have hsq_c : ((3 / L) ^ (3 / q)) ^ 2 = (3 / L) ^ (6 / q) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg (by norm_num) hL.le)]; congr 1; ring
    have hν4 : 0 < Real.sqrt (ν / 4) := Real.sqrt_pos.mpr (by linarith)
    have hexp : (Real.sqrt (ν / 4) * sD -
          ((3 / L) ^ (3 / q) * U * n2) / (2 * Real.sqrt (ν / 4))) ^ 2 =
        (ν / 4) * D - U * ((3 / L) ^ (3 / q) * n2 * sD) +
        ((3 / L) ^ (6 / q) * U ^ 2 * (2 * E)) / ν := by
      rw [sub_sq, mul_pow, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ ν / 4), hsD_sq,
        div_pow, mul_pow, mul_pow, hsq_c, hn2_sq,
        show (2 * Real.sqrt (ν / 4)) ^ 2 = ν by
          rw [mul_pow, Real.sq_sqrt (by linarith : (0 : ℝ) ≤ ν / 4)]; ring]
      field_simp [hν4.ne']
    have hC1_eq : ((3 / L) ^ (6 / q) * U ^ 2 * (2 * E)) / ν =
        prodiSerrinC1 L ν q * U ^ 2 * E := by
      unfold prodiSerrinC1; ring
    linarith [ham, hexp, hC1_eq]
  have hterm2 : prodiSerrinC0 q * U * E ^ (1 - θ) * D ^ θ ≤
      (ν / 4) * D + prodiSerrinC2 ν q * U ^ p * E := by
    have hC0_nn : 0 ≤ prodiSerrinC0 q := by unfold prodiSerrinC0; positivity
    have hy := prodi_serrin_young_absorb (half_pos hν) hq hC0_nn hU_nn hE_nn hD_nn
    simpa only [show (ν / 2) / 2 = ν / 4 by ring, prodiSerrinC2] using hy
  linarith [hcomb, hterm1, hterm2]

/-- **Prodi–Serrin Endpoint Weak Trilinear Estimate on `𝕋³` (`q = ∞, p = 2`)**:
for ANY `w ∈ W^{1,2}(𝕋³; ℝ³)` and ANY `v ∈ L^∞(𝕋³; ℝ³)`:
1. The integrand is `Integrable` on `torusMeas L`.
2. **`|b(w, w, v)| ≤ (ν / 2) * ∫ |dw|² + ν⁻¹ * ‖v‖_{L^∞}² * (½ ∫ ‖w‖²)`**!
See [prodi1959], p. 175, and [serrin1962], Section 2 (endpoint `q = ∞, p = 2`).
Adapted; differs from [prodi1959] in formalization scope. -/
@[main_result, cite prodi1959 "p. 175 (endpoint L^infty weak trilinear estimate)"
  (relation := adapted)]
theorem prodi_serrin_trilinear_bound_w12_linf {L ν : ℝ} (hν : 0 < ν)
    {w v : Vec3 → Vec3} {dw : Fin 3 → Fin 3 → Vec3 → ℝ}
    (hw : MemPeriodicW12Vec L w dw)
    (hw_meas : ∀ k : Fin 3, Measurable (fun x ↦ w x k))
    (hdw_meas : ∀ k i : Fin 3, Measurable (dw k i))
    (hv_meas : ∀ k : Fin 3, Measurable (fun x ↦ v x k))
    (hv_top : MemLp (fun p ↦ Real.sqrt (normSq3 (v (toVec3 p)))) ⊤ (torusMeas L)) :
    let U := torusLinfNorm L (fun x ↦ Real.sqrt (normSq3 (v x)))
    let E := (1 / 2 : ℝ) * torusIntegral3 L (fun x ↦ normSq3 (w x))
    let D := torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dw k i x ^ 2)
    Integrable (fun r : Tri3 ↦
      ∑ k : Fin 3, ∑ i : Fin 3, w (toVec3 r) i * dw k i (toVec3 r) * v (toVec3 r) k)
      (torusMeas L) ∧
    |trilinearConvect3 L w dw v| ≤ (ν / 2) * D + (U ^ 2 / ν) * E := by
  intro U E D
  have hU_nn : 0 ≤ U := torusLinfNorm_nonneg L _
  have hE_nn : 0 ≤ E := mul_nonneg (by norm_num) (torusIntegral3_nonneg fun _ _ ↦ normSq3_nonneg _)
  have hD_nn : 0 ≤ D := torusIntegral3_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hi_w : Integrable (fun q : Tri3 ↦ normSq3 (w (toVec3 q))) (torusMeas L) := by
    have hi_k : ∀ k : Fin 3, Integrable (fun q : Tri3 ↦ w (toVec3 q) k ^ 2) (torusMeas L) :=
      fun k ↦ by
        simpa [Real.norm_eq_abs, sq_abs] using
          ((hw k).2.2.1).integrable_norm_rpow (by norm_num) (by norm_num)
    have heq : (fun q : Tri3 ↦ normSq3 (w (toVec3 q))) =
        fun q ↦ (w (toVec3 q) 0 ^ 2 + w (toVec3 q) 1 ^ 2) + w (toVec3 q) 2 ^ 2 := by
      funext q; dsimp [normSq3, dot3]; ring
    rw [heq]; exact ((hi_k 0).add (hi_k 1)).add (hi_k 2)
  have hi_d : Integrable (fun q : Tri3 ↦ ∑ k : Fin 3, ∑ i : Fin 3, dw k i (toVec3 q) ^ 2)
      (torusMeas L) :=
    integrable_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun i _ ↦ by
      simpa [Real.norm_eq_abs, sq_abs] using
        ((hw k).2.2.2.1 i).integrable_norm_rpow (by norm_num) (by norm_num)
  have hpt_amgm : ∀ (a b : ℝ), 0 ≤ a → 0 ≤ b →
      U * a * b ≤ (ν / 2) * b ^ 2 + (U ^ 2 / (2 * ν)) * a ^ 2 := fun a b ha hb ↦ by
    have hsq := sq_nonneg (ν * b - U * a)
    have hdiv := (le_div_iff₀ (by positivity : 0 < 2 * ν)).mpr (by linarith :
      (U * a * b) * (2 * ν) ≤ ν ^ 2 * b ^ 2 + U ^ 2 * a ^ 2)
    have hrhs : (ν ^ 2 * b ^ 2 + U ^ 2 * a ^ 2) / (2 * ν) =
        (ν / 2) * b ^ 2 + (U ^ 2 / (2 * ν)) * a ^ 2 := by field_simp [hν.ne']
    linarith
  have hi_rhs : Integrable (fun q : Tri3 ↦
      (ν / 2) * (∑ k : Fin 3, ∑ i : Fin 3, dw k i (toVec3 q) ^ 2) +
      (U ^ 2 / (2 * ν)) * normSq3 (w (toVec3 q))) (torusMeas L) :=
    (hi_d.const_mul (ν / 2)).add (hi_w.const_mul (U ^ 2 / (2 * ν)))
  have hm_tri : Measurable (fun q : Tri3 ↦
      ∑ k : Fin 3, ∑ i : Fin 3, w (toVec3 q) i * dw k i (toVec3 q) * v (toVec3 q) k) :=
    Finset.measurable_sum _ fun k _ ↦ Finset.measurable_sum _ fun i _ ↦
      (((hw_meas i).comp continuous_toVec3.measurable).mul
        ((hdw_meas k i).comp continuous_toVec3.measurable)).mul
        ((hv_meas k).comp continuous_toVec3.measurable)
  have hae_bd : ∀ᵐ q : Tri3 ∂torusMeas L,
      |∑ k : Fin 3, ∑ i : Fin 3, w (toVec3 q) i * dw k i (toVec3 q) * v (toVec3 q) k| ≤
        (ν / 2) * (∑ k : Fin 3, ∑ i : Fin 3, dw k i (toVec3 q) ^ 2) +
        (U ^ 2 / (2 * ν)) * normSq3 (w (toVec3 q)) := by
    filter_upwards [ae_abs_le_torusLinfNorm (f := fun x ↦ Real.sqrt (normSq3 (v x))) hv_top]
      with q hq
    rw [abs_of_nonneg (Real.sqrt_nonneg _)] at hq
    have hcs := abs_trilinear_pointwise_le (w (toVec3 q)) (fun k i ↦ dw k i (toVec3 q))
      (v (toVec3 q))
    have h1 := mul_le_mul_of_nonneg_left hq
      (mul_nonneg (Real.sqrt_nonneg (normSq3 (w (toVec3 q))))
        (Real.sqrt_nonneg (∑ k : Fin 3, ∑ i : Fin 3, dw k i (toVec3 q) ^ 2)))
    have h2 := hpt_amgm (Real.sqrt (normSq3 (w (toVec3 q))))
      (Real.sqrt (∑ k : Fin 3, ∑ i : Fin 3, dw k i (toVec3 q) ^ 2))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Real.sq_sqrt (normSq3_nonneg _)] at h2
    linarith
  have hi_tri : Integrable (fun q : Tri3 ↦
      ∑ k : Fin 3, ∑ i : Fin 3, w (toVec3 q) i * dw k i (toVec3 q) * v (toVec3 q) k)
      (torusMeas L) :=
    hi_rhs.mono' hm_tri.aestronglyMeasurable (by
      filter_upwards [hae_bd] with q hq; simpa [Real.norm_eq_abs] using hq)
  refine ⟨hi_tri, ?_⟩
  calc |trilinearConvect3 L w dw v|
      ≤ ∫ q : Tri3, |∑ k : Fin 3, ∑ i : Fin 3,
          w (toVec3 q) i * dw k i (toVec3 q) * v (toVec3 q) k| ∂torusMeas L :=
        abs_integral_le_integral_abs
    _ ≤ ∫ q : Tri3,
          ((ν / 2) * (∑ k : Fin 3, ∑ i : Fin 3, dw k i (toVec3 q) ^ 2) +
           (U ^ 2 / (2 * ν)) * normSq3 (w (toVec3 q))) ∂torusMeas L :=
        integral_mono_ae hi_tri.abs hi_rhs hae_bd
    _ = (ν / 2) * D + (U ^ 2 / ν) * E := by
        rw [integral_add (hi_d.const_mul _) (hi_w.const_mul _),
          integral_const_mul, integral_const_mul]
        dsimp [D, E, torusIntegral3]; ring

/-- **Prodi–Serrin Relative Energy Inequality**:
from (a) the Leray–Hopf energy inequality for weak solution `u`,
(b) the energy equality for strong solution `v`,
(c) the weak momentum equation for `u` tested against `v` combined with `v`'s equation tested
against `u`, and
(d) skew-symmetry of `trilinearConvect3`,
proves EXACTLY for `w = u - v`:
`½ ‖w(t)‖₂² + ν ∫₀ᵗ ‖dw(s)‖₂² ds ≤ ½ ‖w(0)‖₂² + ∫₀ᵗ b(w(s), w(s), v(s)) ds`. -/
lemma leray_hopf_relative_energy_ineq {ν : ℝ}
    {Eu Ev Ew Euv Du Dv Dw Duv Buv Bvv Bww : ℝ}
    (hEu : Eu + ν * Du ≤ 0)
    (hEv : Ev + ν * Dv = 0)
    (hEw : Ew = Eu + Ev - 2 * Euv)
    (hDw : Dw = Du + Dv - 2 * Duv)
    (hcross : Euv + ν * Duv = -(1 / 2 : ℝ) * (Buv + Bvv))
    (hskew : Bww = Buv + Bvv) :
    Ew + ν * Dw ≤ Bww := by
  have hνDw : ν * Dw = ν * Du + ν * Dv - 2 * (ν * Duv) := by rw [hDw]; ring
  linarith

/-- **Ladyzhenskaya–Prodi–Serrin Weak–Strong Stability on `𝕋³` (`3 < q < ∞`, `2/p + 3/q = 1`)**:
for ANY weak solution `u` and strong solution `v ∈ L^p(0, T; L^q(𝕋³))` (`IntegrableOn (U^p)`,
NO `ContinuousOn` in space OR time!) whose difference `w = u - v` satisfies the Prodi–Serrin
relative energy inequality on `[0, T]`, proves the exact quantitative `L^∞_t L²_x ∩ L²_t H¹_x`
stability estimate:
**`‖w(t)‖₂² + ν ∫₀ᵗ ‖∇w(s)‖₂² ds ≤ ‖w(0)‖₂² * exp(∫₀ᵗ (2 C₁ U(s)² + 2 C₂ U(s)^p) ds)`**!
See [prodi1959], p. 176, and [serrin1962], Section 2.
Adapted; differs from [prodi1959] in formalization scope. -/
@[main_result, cite prodi1959 "Main Theorem (weak-strong stability in L^p_t L^q_x)"
  (relation := adapted)]
theorem prodi_serrin_weak_strong_stability {L ν q T M : ℝ}
    (hL : 0 < L) (hν : 0 < ν) (hq : 3 < q) (hT : 0 ≤ T) (hM : 0 ≤ M)
    {w v : ℝ → Vec3 → Vec3} {dw : ℝ → Fin 3 → Fin 3 → Vec3 → ℝ}
    (hw : ∀ s ∈ Ioc 0 T, MemPeriodicW12Vec L (w s) (dw s))
    (hw_meas : ∀ s ∈ Ioc 0 T, ∀ k : Fin 3, Measurable (fun x ↦ w s x k))
    (hdw_meas : ∀ s ∈ Ioc 0 T, ∀ k i : Fin 3, Measurable (dw s k i))
    (hv_meas : ∀ s ∈ Ioc 0 T, ∀ k : Fin 3, Measurable (fun x ↦ v s x k))
    (hv_lp : ∀ s ∈ Ioc 0 T, MemLp (fun r ↦ Real.sqrt (normSq3 (v s (toVec3 r))))
      (ENNReal.ofReal q) (torusMeas L))
    (hU_meas : AEStronglyMeasurable
      (fun s ↦ torusLpNorm L q (fun x ↦ Real.sqrt (normSq3 (v s x))))
      (volume.restrict (Ioc 0 T)))
    (hU_int : IntegrableOn
      (fun s ↦ torusLpNorm L q (fun x ↦ Real.sqrt (normSq3 (v s x))) ^ (2 * q / (q - 3)))
      (Ioc 0 T) volume)
    (hE_meas : AEStronglyMeasurable
      (fun s ↦ torusIntegral3 L (fun x ↦ normSq3 (w s x)))
      (volume.restrict (Ioc 0 T)))
    (hE_bd : ∀ s ∈ Ioc 0 T, torusIntegral3 L (fun x ↦ normSq3 (w s x)) ≤ M)
    (hE0_bd : torusIntegral3 L (fun x ↦ normSq3 (w 0 x)) ≤ M)
    (hrel : ∀ t ∈ Icc 0 T,
      (1 / 2 : ℝ) * torusIntegral3 L (fun x ↦ normSq3 (w t x)) +
      ν * ∫ s in Ioc 0 t, torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dw s k i x ^ 2) ≤
      (1 / 2 : ℝ) * torusIntegral3 L (fun x ↦ normSq3 (w 0 x)) +
      ∫ s in Ioc 0 t, trilinearConvect3 L (w s) (dw s) (v s))
    (hb_int : ∀ t ∈ Icc 0 T,
      IntegrableOn (fun s ↦ trilinearConvect3 L (w s) (dw s) (v s)) (Ioc 0 t) volume)
    (hD_int : ∀ t ∈ Icc 0 T,
      IntegrableOn (fun s ↦ torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dw s k i x ^ 2))
        (Ioc 0 t) volume) :
    let p := 2 * q / (q - 3)
    let U := fun s ↦ torusLpNorm L q (fun x ↦ Real.sqrt (normSq3 (v s x)))
    let G := fun s ↦ prodiSerrinC1 L ν q * U s ^ 2 + prodiSerrinC2 ν q * U s ^ p
    ∀ t ∈ Icc 0 T,
      torusIntegral3 L (fun x ↦ normSq3 (w t x)) +
      ν * ∫ s in Ioc 0 t, torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dw s k i x ^ 2) ≤
        torusIntegral3 L (fun x ↦ normSq3 (w 0 x)) * Real.exp (∫ s in Ioc 0 t, G s) := by
  intro p U G
  let E : ℝ → ℝ := fun s ↦ torusIntegral3 L (fun x ↦ normSq3 (w s x))
  let D : ℝ → ℝ := fun s ↦ torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dw s k i x ^ 2)
  have hC1_nn : 0 ≤ prodiSerrinC1 L ν q := by unfold prodiSerrinC1; positivity
  have hC2_nn : 0 ≤ prodiSerrinC2 ν q := by
    unfold prodiSerrinC2 prodiSerrinC0
    have h1θ : 0 ≤ 1 - (q + 3) / (2 * q) := by
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
    positivity
  have hU_nn : ∀ s, 0 ≤ U s := fun s ↦ torusLpNorm_nonneg L q _
  have hG_nn : ∀ s ∈ Ioc 0 T, 0 ≤ G s := fun s _ ↦
    add_nonneg (mul_nonneg hC1_nn (sq_nonneg _)) (mul_nonneg hC2_nn (Real.rpow_nonneg (hU_nn s) _))
  have hp_gt2 : 2 < p := (prodi_serrin_exponent_identities hq).1
  have hU2_int : IntegrableOn (fun s ↦ U s ^ 2) (Ioc 0 T) volume :=
    integrableOn_sq_of_integrableOn_rpow hT hp_gt2 (fun s _ ↦ hU_nn s) hU_meas hU_int
  have hG_int : IntegrableOn G (Ioc 0 T) volume :=
    (hU2_int.const_mul _).add (hU_int.const_mul _)
  have hD_nn : ∀ s ∈ Ioc 0 T, 0 ≤ D s := fun _ _ ↦
    torusIntegral3_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hE_nn : ∀ s ∈ Ioc 0 T, 0 ≤ E s := fun _ _ ↦ torusIntegral3_nonneg fun _ _ ↦ normSq3_nonneg _
  have hE0_nn : 0 ≤ E 0 := torusIntegral3_nonneg fun _ _ ↦ normSq3_nonneg _
  have hineq : ∀ t ∈ Icc 0 T,
      E t + ν * ∫ s in Ioc 0 t, D s ≤ E 0 + ∫ s in Ioc 0 t, G s * E s := fun t ht ↦ by
    have hGE_int : IntegrableOn (fun s ↦ G s * E s) (Ioc 0 t) volume :=
      (hG_int.mono_set (Ioc_subset_Ioc_right ht.2)).mul_bdd
        (hE_meas.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl))
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            rw [Real.norm_of_nonneg (hE_nn s ⟨hs.1, hs.2.trans ht.2⟩)]
            exact hE_bd s ⟨hs.1, hs.2.trans ht.2⟩)
    have hpt : ∫ s in Ioc 0 t, trilinearConvect3 L (w s) (dw s) (v s) ≤
        ((ν / 2) * (∫ s in Ioc 0 t, D s)) + ((1 / 2 : ℝ) * (∫ s in Ioc 0 t, G s * E s)) := by
      have hi1 : IntegrableOn (fun s ↦ (ν / 2) * D s) (Ioc 0 t) volume :=
        (hD_int t ht).const_mul (ν / 2)
      have hi2 : IntegrableOn (fun s ↦ (1 / 2 : ℝ) * (G s * E s)) (Ioc 0 t) volume :=
        hGE_int.const_mul (1 / 2 : ℝ)
      have hrhs_eq : ∫ s in Ioc 0 t, ((ν / 2) * D s + (1 / 2 : ℝ) * (G s * E s)) =
          ((ν / 2) * (∫ s in Ioc 0 t, D s)) + ((1 / 2 : ℝ) * (∫ s in Ioc 0 t, G s * E s)) :=
        (integral_add hi1 hi2).trans
          (congrArg₂ (· + ·) (integral_const_mul (ν / 2) D)
            (integral_const_mul (1 / 2 : ℝ) (fun s ↦ G s * E s)))
      rw [← hrhs_eq]
      refine integral_mono_ae (hb_int t ht) (hi1.add hi2) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs' : s ∈ Ioc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have hb := (prodi_serrin_trilinear_bound_w12 hL hν hq (hw s hs') (hw_meas s hs')
        (hdw_meas s hs') (hv_meas s hs') (hv_lp s hs')).2
      have hle := (le_abs_self _).trans hb
      dsimp only [D, E, G, U, p] at hle ⊢
      linarith
    have hr : (1 / 2 : ℝ) * E t + ν * (∫ s in Ioc 0 t, D s) ≤
        (1 / 2 : ℝ) * E 0 + (∫ s in Ioc 0 t, trilinearConvect3 L (w s) (dw s) (v s)) :=
      hrel t ht
    linarith [hr, hpt]
  exact integral_gronwall_dissipation_l1 hT hE0_nn hM hν.le hE0_bd hG_nn hG_int hD_nn
    hE_meas hE_nn hE_bd hineq

/-- **Ladyzhenskaya–Prodi–Serrin Weak–Strong Uniqueness on `𝕋³` (`3 < q < ∞`, `2/p + 3/q = 1`)**:
if `u(0) =ᵐ v(0)` and `v ∈ L^p(0, T; L^q(𝕋³))`, then `w = u - v` satisfies
**`w t =ᵐ[torusMeas L] 0`** for ALL `t ∈ [0, T]` AND
**`∫_{Ioc 0 T} ∫_{𝕋³} |∇w(s, x)|² dx ds = 0`**!
This differs from [serrin1962] / [prodi1959] in that it works on the periodic torus `𝕋³` and takes
the Leray–Hopf relative energy inequality `hrel` directly as a hypothesis (rather than proving
existence of weak solutions on bounded `Ω` with Dirichlet boundary conditions, or treating the
borderline `q = 3, p = ∞` Escauriaza–Seregin–Šverák endpoint).
See [prodi1959], Main Theorem, and [serrin1962], Theorem 1. -/
@[main_result, cite prodi1959 "Main Theorem (weak-strong uniqueness, 3 < q < infty)"
  (relation := adapted)]
theorem prodi_serrin_weak_strong_uniqueness {L ν q T M : ℝ}
    (hL : 0 < L) (hν : 0 < ν) (hq : 3 < q) (hT : 0 ≤ T) (hM : 0 ≤ M)
    {w v : ℝ → Vec3 → Vec3} {dw : ℝ → Fin 3 → Fin 3 → Vec3 → ℝ}
    (hw : ∀ s ∈ Ioc 0 T, MemPeriodicW12Vec L (w s) (dw s))
    (hw_meas : ∀ s ∈ Ioc 0 T, ∀ k : Fin 3, Measurable (fun x ↦ w s x k))
    (hdw_meas : ∀ s ∈ Ioc 0 T, ∀ k i : Fin 3, Measurable (dw s k i))
    (hv_meas : ∀ s ∈ Ioc 0 T, ∀ k : Fin 3, Measurable (fun x ↦ v s x k))
    (hv_lp : ∀ s ∈ Ioc 0 T, MemLp (fun r ↦ Real.sqrt (normSq3 (v s (toVec3 r))))
      (ENNReal.ofReal q) (torusMeas L))
    (hU_meas : AEStronglyMeasurable
      (fun s ↦ torusLpNorm L q (fun x ↦ Real.sqrt (normSq3 (v s x))))
      (volume.restrict (Ioc 0 T)))
    (hU_int : IntegrableOn
      (fun s ↦ torusLpNorm L q (fun x ↦ Real.sqrt (normSq3 (v s x))) ^ (2 * q / (q - 3)))
      (Ioc 0 T) volume)
    (hE_meas : AEStronglyMeasurable
      (fun s ↦ torusIntegral3 L (fun x ↦ normSq3 (w s x)))
      (volume.restrict (Ioc 0 T)))
    (hE_bd : ∀ s ∈ Ioc 0 T, torusIntegral3 L (fun x ↦ normSq3 (w s x)) ≤ M)
    (hE0_zero : torusIntegral3 L (fun x ↦ normSq3 (w 0 x)) = 0)
    (hrel : ∀ t ∈ Icc 0 T,
      (1 / 2 : ℝ) * torusIntegral3 L (fun x ↦ normSq3 (w t x)) +
      ν * ∫ s in Ioc 0 t, torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dw s k i x ^ 2) ≤
      (1 / 2 : ℝ) * torusIntegral3 L (fun x ↦ normSq3 (w 0 x)) +
      ∫ s in Ioc 0 t, trilinearConvect3 L (w s) (dw s) (v s))
    (hb_int : ∀ t ∈ Icc 0 T,
      IntegrableOn (fun s ↦ trilinearConvect3 L (w s) (dw s) (v s)) (Ioc 0 t) volume)
    (hD_int : ∀ t ∈ Icc 0 T,
      IntegrableOn (fun s ↦ torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dw s k i x ^ 2))
        (Ioc 0 t) volume) :
    (∀ t ∈ Icc 0 T, torusIntegral3 L (fun x ↦ normSq3 (w t x)) = 0) ∧
    (∀ t ∈ Ioc 0 T, (fun r : Tri3 ↦ w t (toVec3 r)) =ᵐ[torusMeas L] 0) ∧
    ∫ s in Ioc 0 T, torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dw s k i x ^ 2) = 0 := by
  have hstab := prodi_serrin_weak_strong_stability hL hν hq hT hM hw hw_meas hdw_meas
    hv_meas hv_lp hU_meas hU_int hE_meas hE_bd (by rw [hE0_zero]; exact hM) hrel hb_int hD_int
  have hE_zero : ∀ t ∈ Icc 0 T, torusIntegral3 L (fun x ↦ normSq3 (w t x)) = 0 := fun t ht ↦ by
    have hs := hstab t ht; rw [hE0_zero, zero_mul] at hs
    have hd_nn : 0 ≤ ∫ s in Ioc 0 t,
        torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dw s k i x ^ 2) :=
      integral_nonneg_of_ae (Eventually.of_forall fun _ ↦
        torusIntegral3_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have he_nn : 0 ≤ torusIntegral3 L (fun x ↦ normSq3 (w t x)) :=
      torusIntegral3_nonneg fun _ _ ↦ normSq3_nonneg _
    nlinarith [hν]
  have hD_zero : ∫ s in Ioc 0 T,
      torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dw s k i x ^ 2) = 0 := by
    have hs := hstab T ⟨hT, le_rfl⟩; rw [hE0_zero, zero_mul] at hs
    have he_nn : 0 ≤ torusIntegral3 L (fun x ↦ normSq3 (w T x)) :=
      torusIntegral3_nonneg fun _ _ ↦ normSq3_nonneg _
    have hd_nn : 0 ≤ ∫ s in Ioc 0 T,
        torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dw s k i x ^ 2) :=
      integral_nonneg_of_ae (Eventually.of_forall fun _ ↦
        torusIntegral3_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    nlinarith [hν]
  refine ⟨hE_zero, fun t ht ↦ ?_, hD_zero⟩
  have hi_k : ∀ k : Fin 3, Integrable (fun r : Tri3 ↦ w t (toVec3 r) k ^ 2) (torusMeas L) :=
    fun k ↦ by
      simpa [Real.norm_eq_abs, sq_abs] using
        ((hw t ht k).2.2.1).integrable_norm_rpow (by norm_num) (by norm_num)
  have hi_ns : Integrable (fun r : Tri3 ↦ normSq3 (w t (toVec3 r))) (torusMeas L) := by
    have heq : (fun r : Tri3 ↦ normSq3 (w t (toVec3 r))) =
        fun r ↦ (w t (toVec3 r) 0 ^ 2 + w t (toVec3 r) 1 ^ 2) + w t (toVec3 r) 2 ^ 2 := by
      funext r; dsimp [normSq3, dot3]; ring
    rw [heq]; exact ((hi_k 0).add (hi_k 1)).add (hi_k 2)
  have hae0 : (fun r : Tri3 ↦ normSq3 (w t (toVec3 r))) =ᵐ[torusMeas L] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun r ↦ normSq3_nonneg _) hi_ns).mp
      (hE_zero t ⟨ht.1.le, ht.2⟩)
  filter_upwards [hae0] with r hr
  dsimp only [Pi.zero_apply, normSq3, dot3] at hr ⊢
  ext k
  have h0 : w t (toVec3 r) 0 = 0 := by
    nlinarith [mul_self_nonneg (w t (toVec3 r) 0), mul_self_nonneg (w t (toVec3 r) 1),
      mul_self_nonneg (w t (toVec3 r) 2)]
  have h1 : w t (toVec3 r) 1 = 0 := by
    nlinarith [mul_self_nonneg (w t (toVec3 r) 0), mul_self_nonneg (w t (toVec3 r) 1),
      mul_self_nonneg (w t (toVec3 r) 2)]
  have h2 : w t (toVec3 r) 2 = 0 := by
    nlinarith [mul_self_nonneg (w t (toVec3 r) 0), mul_self_nonneg (w t (toVec3 r) 1),
      mul_self_nonneg (w t (toVec3 r) 2)]
  fin_cases k <;> assumption

/-- **Endpoint Ladyzhenskaya–Prodi–Serrin Weak–Strong Stability on `𝕋³` (`q = ∞, p = 2`)**:
for ANY `v ∈ L²(0, T; L^∞(𝕋³))`, proves:
**`‖w(t)‖₂² + ν ∫₀ᵗ ‖∇w(s)‖₂² ds ≤ ‖w(0)‖₂² * exp(ν⁻¹ ∫₀ᵗ ‖v(s)‖_{L^∞}² ds)`**!
Adapted from [prodi1959]; differs from the cited statement in formalization scope. -/
@[main_result, cite prodi1959 "Main Theorem (endpoint L^2_t L^infty_x stability)"
  (relation := adapted)]
theorem prodi_serrin_weak_strong_stability_linf {L ν T M : ℝ}
    (hν : 0 < ν) (hT : 0 ≤ T) (hM : 0 ≤ M)
    {w v : ℝ → Vec3 → Vec3} {dw : ℝ → Fin 3 → Fin 3 → Vec3 → ℝ}
    (hw : ∀ s ∈ Ioc 0 T, MemPeriodicW12Vec L (w s) (dw s))
    (hw_meas : ∀ s ∈ Ioc 0 T, ∀ k : Fin 3, Measurable (fun x ↦ w s x k))
    (hdw_meas : ∀ s ∈ Ioc 0 T, ∀ k i : Fin 3, Measurable (dw s k i))
    (hv_meas : ∀ s ∈ Ioc 0 T, ∀ k : Fin 3, Measurable (fun x ↦ v s x k))
    (hv_top : ∀ s ∈ Ioc 0 T, MemLp (fun r ↦ Real.sqrt (normSq3 (v s (toVec3 r))))
      ⊤ (torusMeas L))
    (hU_int : IntegrableOn
      (fun s ↦ torusLinfNorm L (fun x ↦ Real.sqrt (normSq3 (v s x))) ^ 2) (Ioc 0 T) volume)
    (hE_meas : AEStronglyMeasurable
      (fun s ↦ torusIntegral3 L (fun x ↦ normSq3 (w s x))) (volume.restrict (Ioc 0 T)))
    (hE_bd : ∀ s ∈ Ioc 0 T, torusIntegral3 L (fun x ↦ normSq3 (w s x)) ≤ M)
    (hE0_bd : torusIntegral3 L (fun x ↦ normSq3 (w 0 x)) ≤ M)
    (hrel : ∀ t ∈ Icc 0 T,
      (1 / 2 : ℝ) * torusIntegral3 L (fun x ↦ normSq3 (w t x)) +
      ν * ∫ s in Ioc 0 t, torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dw s k i x ^ 2) ≤
      (1 / 2 : ℝ) * torusIntegral3 L (fun x ↦ normSq3 (w 0 x)) +
      ∫ s in Ioc 0 t, trilinearConvect3 L (w s) (dw s) (v s))
    (hb_int : ∀ t ∈ Icc 0 T,
      IntegrableOn (fun s ↦ trilinearConvect3 L (w s) (dw s) (v s)) (Ioc 0 t) volume)
    (hD_int : ∀ t ∈ Icc 0 T,
      IntegrableOn (fun s ↦ torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dw s k i x ^ 2))
        (Ioc 0 t) volume) :
    let U := fun s ↦ torusLinfNorm L (fun x ↦ Real.sqrt (normSq3 (v s x)))
    ∀ t ∈ Icc 0 T,
      torusIntegral3 L (fun x ↦ normSq3 (w t x)) +
      ν * ∫ s in Ioc 0 t, torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dw s k i x ^ 2) ≤
        torusIntegral3 L (fun x ↦ normSq3 (w 0 x)) *
          Real.exp (∫ s in Ioc 0 t, U s ^ 2 / ν) := by
  intro U
  let E : ℝ → ℝ := fun s ↦ torusIntegral3 L (fun x ↦ normSq3 (w s x))
  let D : ℝ → ℝ := fun s ↦ torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dw s k i x ^ 2)
  let G : ℝ → ℝ := fun s ↦ U s ^ 2 / ν
  have hG_nn : ∀ s ∈ Ioc 0 T, 0 ≤ G s := fun _ _ ↦ by dsimp [G]; positivity
  have hG_int : IntegrableOn G (Ioc 0 T) volume := hU_int.div_const ν
  have hD_nn : ∀ s ∈ Ioc 0 T, 0 ≤ D s := fun _ _ ↦
    torusIntegral3_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hE_nn : ∀ s ∈ Ioc 0 T, 0 ≤ E s := fun _ _ ↦ torusIntegral3_nonneg fun _ _ ↦ normSq3_nonneg _
  have hE0_nn : 0 ≤ E 0 := torusIntegral3_nonneg fun _ _ ↦ normSq3_nonneg _
  have hineq : ∀ t ∈ Icc 0 T,
      E t + ν * ∫ s in Ioc 0 t, D s ≤ E 0 + ∫ s in Ioc 0 t, G s * E s := fun t ht ↦ by
    have hGE_int : IntegrableOn (fun s ↦ G s * E s) (Ioc 0 t) volume :=
      (hG_int.mono_set (Ioc_subset_Ioc_right ht.2)).mul_bdd
        (hE_meas.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl))
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            rw [Real.norm_of_nonneg (hE_nn s ⟨hs.1, hs.2.trans ht.2⟩)]
            exact hE_bd s ⟨hs.1, hs.2.trans ht.2⟩)
    have hpt : ∫ s in Ioc 0 t, trilinearConvect3 L (w s) (dw s) (v s) ≤
        ((ν / 2) * (∫ s in Ioc 0 t, D s)) + ((1 / 2 : ℝ) * (∫ s in Ioc 0 t, G s * E s)) := by
      have hi1 : IntegrableOn (fun s ↦ (ν / 2) * D s) (Ioc 0 t) volume :=
        (hD_int t ht).const_mul (ν / 2)
      have hi2 : IntegrableOn (fun s ↦ (1 / 2 : ℝ) * (G s * E s)) (Ioc 0 t) volume :=
        hGE_int.const_mul (1 / 2 : ℝ)
      have hrhs_eq : ∫ s in Ioc 0 t, ((ν / 2) * D s + (1 / 2 : ℝ) * (G s * E s)) =
          ((ν / 2) * (∫ s in Ioc 0 t, D s)) + ((1 / 2 : ℝ) * (∫ s in Ioc 0 t, G s * E s)) :=
        (integral_add hi1 hi2).trans
          (congrArg₂ (· + ·) (integral_const_mul (ν / 2) D)
            (integral_const_mul (1 / 2 : ℝ) (fun s ↦ G s * E s)))
      rw [← hrhs_eq]
      refine integral_mono_ae (hb_int t ht) (hi1.add hi2) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs' : s ∈ Ioc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have hb := (prodi_serrin_trilinear_bound_w12_linf hν (hw s hs') (hw_meas s hs')
        (hdw_meas s hs') (hv_meas s hs') (hv_top s hs')).2
      have hle := (le_abs_self _).trans hb
      dsimp only [D, E, G, U] at hle ⊢
      linarith
    have hr : (1 / 2 : ℝ) * E t + ν * (∫ s in Ioc 0 t, D s) ≤
        (1 / 2 : ℝ) * E 0 + (∫ s in Ioc 0 t, trilinearConvect3 L (w s) (dw s) (v s)) :=
      hrel t ht
    linarith [hr, hpt]
  exact integral_gronwall_dissipation_l1 hT hE0_nn hM hν.le hE0_bd hG_nn hG_int hD_nn
    hE_meas hE_nn hE_bd hineq

/-- **Endpoint Ladyzhenskaya–Prodi–Serrin Weak–Strong Uniqueness on `𝕋³` (`q = ∞, p = 2`)**:
if `u(0) =ᵐ v(0)` and `v ∈ L²(0, T; L^∞(𝕋³))`, then `w = u - v` satisfies
`w t =ᵐ[torusMeas L] 0` for all `t ∈ (0, T]` and `∫₀ᵀ ‖∇w(s)‖₂² ds = 0`.
This differs from [prodi1959] in that it works on the periodic torus `𝕋³` and takes the
Leray–Hopf relative energy inequality `hrel` directly as a hypothesis (rather than proving
existence of weak solutions on bounded `Ω` with Dirichlet boundary conditions). -/
@[main_result, cite prodi1959 "Main Theorem (endpoint weak-strong uniqueness, q = infty)"
  (relation := adapted)]
theorem prodi_serrin_weak_strong_uniqueness_linf {L ν T M : ℝ}
    (hν : 0 < ν) (hT : 0 ≤ T) (hM : 0 ≤ M)
    {w v : ℝ → Vec3 → Vec3} {dw : ℝ → Fin 3 → Fin 3 → Vec3 → ℝ}
    (hw : ∀ s ∈ Ioc 0 T, MemPeriodicW12Vec L (w s) (dw s))
    (hw_meas : ∀ s ∈ Ioc 0 T, ∀ k : Fin 3, Measurable (fun x ↦ w s x k))
    (hdw_meas : ∀ s ∈ Ioc 0 T, ∀ k i : Fin 3, Measurable (dw s k i))
    (hv_meas : ∀ s ∈ Ioc 0 T, ∀ k : Fin 3, Measurable (fun x ↦ v s x k))
    (hv_top : ∀ s ∈ Ioc 0 T, MemLp (fun r ↦ Real.sqrt (normSq3 (v s (toVec3 r))))
      ⊤ (torusMeas L))
    (hU_int : IntegrableOn
      (fun s ↦ torusLinfNorm L (fun x ↦ Real.sqrt (normSq3 (v s x))) ^ 2) (Ioc 0 T) volume)
    (hE_meas : AEStronglyMeasurable
      (fun s ↦ torusIntegral3 L (fun x ↦ normSq3 (w s x))) (volume.restrict (Ioc 0 T)))
    (hE_bd : ∀ s ∈ Ioc 0 T, torusIntegral3 L (fun x ↦ normSq3 (w s x)) ≤ M)
    (hE0_zero : torusIntegral3 L (fun x ↦ normSq3 (w 0 x)) = 0)
    (hrel : ∀ t ∈ Icc 0 T,
      (1 / 2 : ℝ) * torusIntegral3 L (fun x ↦ normSq3 (w t x)) +
      ν * ∫ s in Ioc 0 t, torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dw s k i x ^ 2) ≤
      (1 / 2 : ℝ) * torusIntegral3 L (fun x ↦ normSq3 (w 0 x)) +
      ∫ s in Ioc 0 t, trilinearConvect3 L (w s) (dw s) (v s))
    (hb_int : ∀ t ∈ Icc 0 T,
      IntegrableOn (fun s ↦ trilinearConvect3 L (w s) (dw s) (v s)) (Ioc 0 t) volume)
    (hD_int : ∀ t ∈ Icc 0 T,
      IntegrableOn (fun s ↦ torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dw s k i x ^ 2))
        (Ioc 0 t) volume) :
    (∀ t ∈ Icc 0 T, torusIntegral3 L (fun x ↦ normSq3 (w t x)) = 0) ∧
    (∀ t ∈ Ioc 0 T, (fun r : Tri3 ↦ w t (toVec3 r)) =ᵐ[torusMeas L] 0) ∧
    ∫ s in Ioc 0 T, torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dw s k i x ^ 2) = 0 := by
  have hstab := prodi_serrin_weak_strong_stability_linf hν hT hM hw hw_meas hdw_meas
    hv_meas hv_top hU_int hE_meas hE_bd (by rw [hE0_zero]; exact hM) hrel hb_int hD_int
  have hE_zero : ∀ t ∈ Icc 0 T, torusIntegral3 L (fun x ↦ normSq3 (w t x)) = 0 := fun t ht ↦ by
    have hs := hstab t ht; rw [hE0_zero, zero_mul] at hs
    have hd_nn : 0 ≤ ∫ s in Ioc 0 t,
        torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dw s k i x ^ 2) :=
      integral_nonneg_of_ae (Eventually.of_forall fun _ ↦
        torusIntegral3_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have he_nn : 0 ≤ torusIntegral3 L (fun x ↦ normSq3 (w t x)) :=
      torusIntegral3_nonneg fun _ _ ↦ normSq3_nonneg _
    nlinarith [hν]
  have hD_zero : ∫ s in Ioc 0 T,
      torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dw s k i x ^ 2) = 0 := by
    have hs := hstab T ⟨hT, le_rfl⟩; rw [hE0_zero, zero_mul] at hs
    have he_nn : 0 ≤ torusIntegral3 L (fun x ↦ normSq3 (w T x)) :=
      torusIntegral3_nonneg fun _ _ ↦ normSq3_nonneg _
    have hd_nn : 0 ≤ ∫ s in Ioc 0 T,
        torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dw s k i x ^ 2) :=
      integral_nonneg_of_ae (Eventually.of_forall fun _ ↦
        torusIntegral3_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    nlinarith [hν]
  refine ⟨hE_zero, fun t ht ↦ ?_, hD_zero⟩
  have hi_k : ∀ k : Fin 3, Integrable (fun r : Tri3 ↦ w t (toVec3 r) k ^ 2) (torusMeas L) :=
    fun k ↦ by
      simpa [Real.norm_eq_abs, sq_abs] using
        ((hw t ht k).2.2.1).integrable_norm_rpow (by norm_num) (by norm_num)
  have hi_ns : Integrable (fun r : Tri3 ↦ normSq3 (w t (toVec3 r))) (torusMeas L) := by
    have heq : (fun r : Tri3 ↦ normSq3 (w t (toVec3 r))) =
        fun r ↦ (w t (toVec3 r) 0 ^ 2 + w t (toVec3 r) 1 ^ 2) + w t (toVec3 r) 2 ^ 2 := by
      funext r; dsimp [normSq3, dot3]; ring
    rw [heq]; exact ((hi_k 0).add (hi_k 1)).add (hi_k 2)
  have hae0 : (fun r : Tri3 ↦ normSq3 (w t (toVec3 r))) =ᵐ[torusMeas L] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun r ↦ normSq3_nonneg _) hi_ns).mp
      (hE_zero t ⟨ht.1.le, ht.2⟩)
  filter_upwards [hae0] with r hr
  dsimp only [Pi.zero_apply, normSq3, dot3] at hr ⊢
  ext k
  have h0 : w t (toVec3 r) 0 = 0 := by
    nlinarith [mul_self_nonneg (w t (toVec3 r) 0), mul_self_nonneg (w t (toVec3 r) 1),
      mul_self_nonneg (w t (toVec3 r) 2)]
  have h1 : w t (toVec3 r) 1 = 0 := by
    nlinarith [mul_self_nonneg (w t (toVec3 r) 0), mul_self_nonneg (w t (toVec3 r) 1),
      mul_self_nonneg (w t (toVec3 r) 2)]
  have h2 : w t (toVec3 r) 2 = 0 := by
    nlinarith [mul_self_nonneg (w t (toVec3 r) 0), mul_self_nonneg (w t (toVec3 r) 1),
      mul_self_nonneg (w t (toVec3 r) 2)]
  fin_cases k <;> assumption

/-! #### 6D: Non-Smooth `L^p_t L^q_x` Enstrophy Closure, Endpoint `q = ∞` & Weak Bootstrap -/

/-- **Non-Smooth `L^p(0, T; L^q(𝕋³))` Prodi–Serrin Enstrophy Closure (`3 < q < ∞`)**:
uses `integral_gronwall_dissipation_l1` and `prodi_serrin_trilinear_bound_w12` — **zero**
`ContinuousOn`, **zero** `HasDerivAt`, **zero** `C²` assumptions!
Applies simultaneously to nonlinear NS (`a = u`) AND linearized Oseen advection (`a ≠ u`).
See [serrin1962], Section 3, and [temam2001], Chapter III.
Adapted; differs from [serrin1962] in formalization scope. -/
@[main_result, cite serrin1962 "Section 3 (L^p_t L^q_x enstrophy closure, 3 < q < infty)"
  (relation := adapted)]
theorem prodi_serrin_enstrophy_bound_lp_torus {L ν q T M : ℝ}
    (hL : 0 < L) (hν : 0 < ν) (hq : 3 < q) (hT : 0 ≤ T) (hM : 0 ≤ M)
    {ω a : ℝ → Vec3 → Vec3} {dω : ℝ → Fin 3 → Fin 3 → Vec3 → ℝ}
    (hω : ∀ s ∈ Ioc 0 T, MemPeriodicW12Vec L (ω s) (dω s))
    (hω_meas : ∀ s ∈ Ioc 0 T, ∀ k : Fin 3, Measurable (fun x ↦ ω s x k))
    (hdω_meas : ∀ s ∈ Ioc 0 T, ∀ k i : Fin 3, Measurable (dω s k i))
    (ha_meas : ∀ s ∈ Ioc 0 T, ∀ k : Fin 3, Measurable (fun x ↦ a s x k))
    (ha_lp : ∀ s ∈ Ioc 0 T, MemLp (fun r ↦ Real.sqrt (normSq3 (a s (toVec3 r))))
      (ENNReal.ofReal q) (torusMeas L))
    (hU_meas : AEStronglyMeasurable
      (fun s ↦ torusLpNorm L q (fun x ↦ Real.sqrt (normSq3 (a s x))))
      (volume.restrict (Ioc 0 T)))
    (hU_int : IntegrableOn
      (fun s ↦ torusLpNorm L q (fun x ↦ Real.sqrt (normSq3 (a s x))) ^ (2 * q / (q - 3)))
      (Ioc 0 T) volume)
    (hE_meas : AEStronglyMeasurable
      (fun s ↦ (1 / 2 : ℝ) * torusIntegral3 L (fun x ↦ normSq3 (ω s x)))
      (volume.restrict (Ioc 0 T)))
    (hE_bd : ∀ s ∈ Ioc 0 T, (1 / 2 : ℝ) * torusIntegral3 L (fun x ↦ normSq3 (ω s x)) ≤ M)
    (hE0_bd : (1 / 2 : ℝ) * torusIntegral3 L (fun x ↦ normSq3 (ω 0 x)) ≤ M)
    (hineq_int : ∀ t ∈ Icc 0 T,
      (1 / 2 : ℝ) * torusIntegral3 L (fun x ↦ normSq3 (ω t x)) +
      ν * ∫ s in Ioc 0 t, torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dω s k i x ^ 2) ≤
      (1 / 2 : ℝ) * torusIntegral3 L (fun x ↦ normSq3 (ω 0 x)) -
      ∫ s in Ioc 0 t, trilinearConvect3 L (ω s) (dω s) (a s))
    (hb_int : ∀ t ∈ Icc 0 T,
      IntegrableOn (fun s ↦ trilinearConvect3 L (ω s) (dω s) (a s)) (Ioc 0 t) volume)
    (hD_int : ∀ t ∈ Icc 0 T,
      IntegrableOn (fun s ↦ torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dω s k i x ^ 2))
        (Ioc 0 t) volume) :
    let p := 2 * q / (q - 3)
    let U := fun s ↦ torusLpNorm L q (fun x ↦ Real.sqrt (normSq3 (a s x)))
    let G := fun s ↦ prodiSerrinC1 L ν q * U s ^ 2 + prodiSerrinC2 ν q * U s ^ p
    ∀ t ∈ Icc 0 T,
      (1 / 2 : ℝ) * torusIntegral3 L (fun x ↦ normSq3 (ω t x)) +
      (ν / 2) * ∫ s in Ioc 0 t,
        torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dω s k i x ^ 2) ≤
      (1 / 2 : ℝ) * torusIntegral3 L (fun x ↦ normSq3 (ω 0 x)) *
        Real.exp (∫ s in Ioc 0 t, G s) := by
  intro p U G
  let E : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * torusIntegral3 L (fun x ↦ normSq3 (ω s x))
  let D : ℝ → ℝ := fun s ↦ torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dω s k i x ^ 2)
  have hC1_nn : 0 ≤ prodiSerrinC1 L ν q := by unfold prodiSerrinC1; positivity
  have hC2_nn : 0 ≤ prodiSerrinC2 ν q := by
    unfold prodiSerrinC2 prodiSerrinC0
    have h1θ : 0 ≤ 1 - (q + 3) / (2 * q) := by
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
    positivity
  have hU_nn : ∀ s, 0 ≤ U s := fun s ↦ torusLpNorm_nonneg L q _
  have hG_nn : ∀ s ∈ Ioc 0 T, 0 ≤ G s := fun s _ ↦
    add_nonneg (mul_nonneg hC1_nn (sq_nonneg _)) (mul_nonneg hC2_nn (Real.rpow_nonneg (hU_nn s) _))
  have hp_gt2 : 2 < p := (prodi_serrin_exponent_identities hq).1
  have hG_int : IntegrableOn G (Ioc 0 T) volume :=
    ((integrableOn_sq_of_integrableOn_rpow hT hp_gt2 (fun s _ ↦ hU_nn s) hU_meas hU_int).const_mul
      _).add (hU_int.const_mul _)
  have hD_nn : ∀ s ∈ Ioc 0 T, 0 ≤ D s := fun _ _ ↦
    torusIntegral3_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hE_nn : ∀ s ∈ Ioc 0 T, 0 ≤ E s := fun _ _ ↦
    mul_nonneg (by norm_num) (torusIntegral3_nonneg fun _ _ ↦ normSq3_nonneg _)
  have hE0_nn : 0 ≤ E 0 :=
    mul_nonneg (by norm_num) (torusIntegral3_nonneg fun _ _ ↦ normSq3_nonneg _)
  have hineq : ∀ t ∈ Icc 0 T,
      E t + (ν / 2) * ∫ s in Ioc 0 t, D s ≤ E 0 + ∫ s in Ioc 0 t, G s * E s := fun t ht ↦ by
    have hGE_int : IntegrableOn (fun s ↦ G s * E s) (Ioc 0 t) volume :=
      (hG_int.mono_set (Ioc_subset_Ioc_right ht.2)).mul_bdd
        (hE_meas.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl))
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            rw [Real.norm_of_nonneg (hE_nn s ⟨hs.1, hs.2.trans ht.2⟩)]
            exact hE_bd s ⟨hs.1, hs.2.trans ht.2⟩)
    have hpt : -(∫ s in Ioc 0 t, trilinearConvect3 L (ω s) (dω s) (a s)) ≤
        ((ν / 2) * (∫ s in Ioc 0 t, D s)) + (∫ s in Ioc 0 t, G s * E s) := by
      have hi1 : IntegrableOn (fun s ↦ (ν / 2) * D s) (Ioc 0 t) volume :=
        (hD_int t ht).const_mul (ν / 2)
      have hrhs_eq : ∫ s in Ioc 0 t, ((ν / 2) * D s + G s * E s) =
          ((ν / 2) * (∫ s in Ioc 0 t, D s)) + (∫ s in Ioc 0 t, G s * E s) :=
        (integral_add hi1 hGE_int).trans
          (congrArg₂ (· + ·) (integral_const_mul (ν / 2) D) rfl)
      rw [← integral_neg, ← hrhs_eq]
      refine integral_mono_ae (hb_int t ht).neg (hi1.add hGE_int) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs' : s ∈ Ioc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have hb := (prodi_serrin_trilinear_bound_w12 hL hν hq (hω s hs') (hω_meas s hs')
        (hdω_meas s hs') (ha_meas s hs') (ha_lp s hs')).2
      have hle := (neg_le_abs _).trans hb
      dsimp only [D, E, G, U, p] at hle ⊢
      linarith
    have hr : E t + ν * (∫ s in Ioc 0 t, D s) ≤
        E 0 - (∫ s in Ioc 0 t, trilinearConvect3 L (ω s) (dω s) (a s)) := hineq_int t ht
    linarith [hr, hpt]
  exact integral_gronwall_dissipation_l1 hT hE0_nn hM (half_pos hν).le hE0_bd hG_nn hG_int hD_nn
    hE_meas hE_nn hE_bd hineq

/-- **Endpoint Non-Smooth `L²(0, T; L^∞(𝕋³))` Prodi–Serrin Enstrophy Closure (`q = ∞, p = 2`)**:
for ANY `a ∈ L²(0, T; L^∞(𝕋³))` (NO `ContinuousOn`, NO `HasDerivAt`, NO `C²`!):
**`E(t) + (ν / 2) ∫₀ᵗ D(s) ds ≤ E(0) * exp(ν⁻¹ ∫₀ᵗ ‖a(s)‖_{L^∞}² ds)`**!
Adapted from [serrin1962]; differs from the cited statement in formalization scope. -/
@[main_result, cite serrin1962 "Section 3 (endpoint L^2_t L^infty_x enstrophy closure)"
  (relation := adapted)]
theorem prodi_serrin_linf_enstrophy_bound_lp_torus {L ν T M : ℝ}
    (hν : 0 < ν) (hT : 0 ≤ T) (hM : 0 ≤ M)
    {ω a : ℝ → Vec3 → Vec3} {dω : ℝ → Fin 3 → Fin 3 → Vec3 → ℝ}
    (hω : ∀ s ∈ Ioc 0 T, MemPeriodicW12Vec L (ω s) (dω s))
    (hω_meas : ∀ s ∈ Ioc 0 T, ∀ k : Fin 3, Measurable (fun x ↦ ω s x k))
    (hdω_meas : ∀ s ∈ Ioc 0 T, ∀ k i : Fin 3, Measurable (dω s k i))
    (ha_meas : ∀ s ∈ Ioc 0 T, ∀ k : Fin 3, Measurable (fun x ↦ a s x k))
    (ha_top : ∀ s ∈ Ioc 0 T, MemLp (fun r ↦ Real.sqrt (normSq3 (a s (toVec3 r))))
      ⊤ (torusMeas L))
    (hU_int : IntegrableOn
      (fun s ↦ torusLinfNorm L (fun x ↦ Real.sqrt (normSq3 (a s x))) ^ 2) (Ioc 0 T) volume)
    (hE_meas : AEStronglyMeasurable
      (fun s ↦ (1 / 2 : ℝ) * torusIntegral3 L (fun x ↦ normSq3 (ω s x)))
      (volume.restrict (Ioc 0 T)))
    (hE_bd : ∀ s ∈ Ioc 0 T, (1 / 2 : ℝ) * torusIntegral3 L (fun x ↦ normSq3 (ω s x)) ≤ M)
    (hE0_bd : (1 / 2 : ℝ) * torusIntegral3 L (fun x ↦ normSq3 (ω 0 x)) ≤ M)
    (hineq_int : ∀ t ∈ Icc 0 T,
      (1 / 2 : ℝ) * torusIntegral3 L (fun x ↦ normSq3 (ω t x)) +
      ν * ∫ s in Ioc 0 t, torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dω s k i x ^ 2) ≤
      (1 / 2 : ℝ) * torusIntegral3 L (fun x ↦ normSq3 (ω 0 x)) -
      ∫ s in Ioc 0 t, trilinearConvect3 L (ω s) (dω s) (a s))
    (hb_int : ∀ t ∈ Icc 0 T,
      IntegrableOn (fun s ↦ trilinearConvect3 L (ω s) (dω s) (a s)) (Ioc 0 t) volume)
    (hD_int : ∀ t ∈ Icc 0 T,
      IntegrableOn (fun s ↦ torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dω s k i x ^ 2))
        (Ioc 0 t) volume) :
    let U := fun s ↦ torusLinfNorm L (fun x ↦ Real.sqrt (normSq3 (a s x)))
    ∀ t ∈ Icc 0 T,
      (1 / 2 : ℝ) * torusIntegral3 L (fun x ↦ normSq3 (ω t x)) +
      (ν / 2) * ∫ s in Ioc 0 t,
        torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dω s k i x ^ 2) ≤
      (1 / 2 : ℝ) * torusIntegral3 L (fun x ↦ normSq3 (ω 0 x)) *
        Real.exp (∫ s in Ioc 0 t, U s ^ 2 / ν) := by
  intro U
  let E : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * torusIntegral3 L (fun x ↦ normSq3 (ω s x))
  let D : ℝ → ℝ := fun s ↦ torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dω s k i x ^ 2)
  let G : ℝ → ℝ := fun s ↦ U s ^ 2 / ν
  have hG_nn : ∀ s ∈ Ioc 0 T, 0 ≤ G s := fun _ _ ↦ by dsimp [G]; positivity
  have hG_int : IntegrableOn G (Ioc 0 T) volume := hU_int.div_const ν
  have hD_nn : ∀ s ∈ Ioc 0 T, 0 ≤ D s := fun _ _ ↦
    torusIntegral3_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hE_nn : ∀ s ∈ Ioc 0 T, 0 ≤ E s := fun _ _ ↦
    mul_nonneg (by norm_num) (torusIntegral3_nonneg fun _ _ ↦ normSq3_nonneg _)
  have hE0_nn : 0 ≤ E 0 :=
    mul_nonneg (by norm_num) (torusIntegral3_nonneg fun _ _ ↦ normSq3_nonneg _)
  have hineq : ∀ t ∈ Icc 0 T,
      E t + (ν / 2) * ∫ s in Ioc 0 t, D s ≤ E 0 + ∫ s in Ioc 0 t, G s * E s := fun t ht ↦ by
    have hGE_int : IntegrableOn (fun s ↦ G s * E s) (Ioc 0 t) volume :=
      (hG_int.mono_set (Ioc_subset_Ioc_right ht.2)).mul_bdd
        (hE_meas.mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right ht.2) le_rfl))
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            rw [Real.norm_of_nonneg (hE_nn s ⟨hs.1, hs.2.trans ht.2⟩)]
            exact hE_bd s ⟨hs.1, hs.2.trans ht.2⟩)
    have hpt : -(∫ s in Ioc 0 t, trilinearConvect3 L (ω s) (dω s) (a s)) ≤
        ((ν / 2) * (∫ s in Ioc 0 t, D s)) + (∫ s in Ioc 0 t, G s * E s) := by
      have hi1 : IntegrableOn (fun s ↦ (ν / 2) * D s) (Ioc 0 t) volume :=
        (hD_int t ht).const_mul (ν / 2)
      have hrhs_eq : ∫ s in Ioc 0 t, ((ν / 2) * D s + G s * E s) =
          ((ν / 2) * (∫ s in Ioc 0 t, D s)) + (∫ s in Ioc 0 t, G s * E s) :=
        (integral_add hi1 hGE_int).trans
          (congrArg₂ (· + ·) (integral_const_mul (ν / 2) D) rfl)
      rw [← integral_neg, ← hrhs_eq]
      refine integral_mono_ae (hb_int t ht).neg (hi1.add hGE_int) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs' : s ∈ Ioc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
      have hb := (prodi_serrin_trilinear_bound_w12_linf hν (hω s hs') (hω_meas s hs')
        (hdω_meas s hs') (ha_meas s hs') (ha_top s hs')).2
      have hle := (neg_le_abs _).trans hb
      dsimp only [D, E, G, U] at hle ⊢
      linarith
    have hr : E t + ν * (∫ s in Ioc 0 t, D s) ≤
        E 0 - (∫ s in Ioc 0 t, trilinearConvect3 L (ω s) (dω s) (a s)) := hineq_int t ht
    linarith [hr, hpt]
  exact integral_gronwall_dissipation_l1 hT hE0_nn hM (half_pos hν).le hE0_bd hG_nn hG_int hD_nn
    hE_meas hE_nn hE_bd hineq

private lemma norm_mollify_vec_le {L : ℝ} (hL : 0 < L) {ρ : Vec3 → ℝ} {u : Vec3 → Vec3}
    (hρ_nn : ∀ y, 0 ≤ ρ y) (hρ_c : Continuous ρ) (hρ_cs : HasCompactSupport ρ)
    (hu_per : ∀ k : Fin 3, IsPeriodicExt3 L (fun x ↦ u x k))
    (hu_meas : ∀ k : Fin 3, Measurable (fun x ↦ u x k))
    (hu_l2 : ∀ k : Fin 3, MemLp (fun r ↦ u (toVec3 r) k) 2 (torusMeas L))
    (x : Vec3) :
    Real.sqrt (normSq3 (fun k ↦ torusMollify ρ (fun y ↦ u y k) x)) ≤
      torusMollify ρ (fun y ↦ Real.sqrt (normSq3 (u y))) x := by
  set an : Vec3 := fun k ↦ torusMollify ρ (fun y ↦ u y k) x
  have hcomp_int : ∀ k : Fin 3, Integrable (fun y : Vec3 ↦ ρ y * u (x - y) k) volume := fun k ↦ by
    have hloc := locallyIntegrable_of_periodic_l2 hL (hu_per k) (hu_meas k) (hu_l2 k)
    exact hρ_cs.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hρ_c hloc x
  have hnorm_loc : LocallyIntegrable (fun y ↦ Real.sqrt (normSq3 (u y))) volume := by
    have hper_n : IsPeriodicExt3 L (fun y ↦ Real.sqrt (normSq3 (u y))) := fun z i ↦ by
      have h0 : u (Function.update z i (z i + L)) 0 = u z 0 := hu_per 0 z i
      have h1 : u (Function.update z i (z i + L)) 1 = u z 1 := hu_per 1 z i
      have h2 : u (Function.update z i (z i + L)) 2 = u z 2 := hu_per 2 z i
      dsimp [normSq3, dot3]; rw [h0, h1, h2]
    have hm_n : Measurable (fun y ↦ Real.sqrt (normSq3 (u y))) :=
      Real.continuous_sqrt.measurable.comp (by
        unfold normSq3 dot3
        exact (((hu_meas 0).mul (hu_meas 0)).add ((hu_meas 1).mul (hu_meas 1))).add
          ((hu_meas 2).mul (hu_meas 2)))
    have hl2_n : MemLp (fun r : Tri3 ↦ Real.sqrt (normSq3 (u (toVec3 r)))) 2 (torusMeas L) := by
      have hi_k : ∀ k : Fin 3, Integrable (fun r : Tri3 ↦ u (toVec3 r) k ^ 2) (torusMeas L) :=
        fun k ↦ by
          simpa [Real.norm_eq_abs, sq_abs] using
            (hu_l2 k).integrable_norm_rpow (by norm_num) (by norm_num)
      have heq : (fun r : Tri3 ↦ |Real.sqrt (normSq3 (u (toVec3 r)))| ^ (2 : ℝ)) =
          fun r ↦ (u (toVec3 r) 0 ^ 2 + u (toVec3 r) 1 ^ 2) + u (toVec3 r) 2 ^ 2 := by
        funext r
        rw [abs_of_nonneg (Real.sqrt_nonneg _), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, Real.sq_sqrt (normSq3_nonneg _)]
        dsimp [normSq3, dot3]; ring
      have hi : Integrable (fun r : Tri3 ↦ |Real.sqrt (normSq3 (u (toVec3 r)))| ^ (2 : ℝ))
          (torusMeas L) := heq ▸ ((hi_k 0).add (hi_k 1)).add (hi_k 2)
      have hl : ∫⁻ r : Tri3, ‖Real.sqrt (normSq3 (u (toVec3 r)))‖ₑ ^ (2 : ℝ) ∂torusMeas L =
          ENNReal.ofReal (∫ r : Tri3, |Real.sqrt (normSq3 (u (toVec3 r)))| ^ (2 : ℝ)
            ∂torusMeas L) := by
        rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ ↦ by positivity)]
        congr 1; funext r
        rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
      simpa only [show ENNReal.ofReal (2 : ℝ) = (2 : ℝ≥0∞) by norm_num] using
        memLp_of_lintegral_lt_top (f := fun r : Tri3 ↦ Real.sqrt (normSq3 (u (toVec3 r))))
          (by norm_num : (0 : ℝ) < 2)
          (hm_n.comp continuous_toVec3.measurable).aestronglyMeasurable
          (hl.symm ▸ ENNReal.ofReal_lt_top)
    exact locallyIntegrable_of_periodic_l2 hL hper_n hm_n hl2_n
  have hnorm_int : Integrable (fun y : Vec3 ↦ ρ y * Real.sqrt (normSq3 (u (x - y)))) volume :=
    hρ_cs.convolutionExists_left (ContinuousLinearMap.lsmul ℝ ℝ) hρ_c hnorm_loc x
  have hself : dot3 an an ≤
      Real.sqrt (normSq3 an) * torusMollify ρ (fun y ↦ Real.sqrt (normSq3 (u y))) x := by
    have hsum_int : Integrable (fun y : Vec3 ↦
        ρ y * u (x - y) 0 * an 0 + ρ y * u (x - y) 1 * an 1 + ρ y * u (x - y) 2 * an 2) volume :=
      (((hcomp_int 0).mul_const (an 0)).add ((hcomp_int 1).mul_const (an 1))).add
        ((hcomp_int 2).mul_const (an 2))
    have hlhs_eq : dot3 an an = ∫ y : Vec3,
        (ρ y * u (x - y) 0 * an 0 + ρ y * u (x - y) 1 * an 1 + ρ y * u (x - y) 2 * an 2) := by
      have h1 := integral_add
        (((hcomp_int 0).mul_const (an 0)).add ((hcomp_int 1).mul_const (an 1)))
        ((hcomp_int 2).mul_const (an 2))
      have h2 := integral_add ((hcomp_int 0).mul_const (an 0)) ((hcomp_int 1).mul_const (an 1))
      have hm0 := integral_mul_const (μ := volume) (an 0) (fun y : Vec3 ↦ ρ y * u (x - y) 0)
      have hm1 := integral_mul_const (μ := volume) (an 1) (fun y : Vec3 ↦ ρ y * u (x - y) 1)
      have hm2 := integral_mul_const (μ := volume) (an 2) (fun y : Vec3 ↦ ρ y * u (x - y) 2)
      dsimp only [dot3, an, torusMollify]
      exact (h1.trans (congrArg₂ (· + ·) (h2.trans (congrArg₂ (· + ·) hm0 hm1)) hm2)).symm
    have hrhs_eq : Real.sqrt (normSq3 an) * torusMollify ρ (fun y ↦ Real.sqrt (normSq3 (u y))) x =
        ∫ y : Vec3, Real.sqrt (normSq3 an) * (ρ y * Real.sqrt (normSq3 (u (x - y)))) := by
      unfold torusMollify; rw [integral_const_mul]
    rw [hlhs_eq, hrhs_eq]
    refine integral_mono hsum_int (hnorm_int.const_mul _) fun y ↦ ?_
    have hcs := (le_abs_self _).trans (abs_dot3_le_sqrt_mul_sqrt (u (x - y)) an)
    dsimp [dot3] at hcs
    nlinarith [hρ_nn y]
  by_cases hz : Real.sqrt (normSq3 an) = 0
  · rw [hz]; exact integral_nonneg fun y ↦ mul_nonneg (hρ_nn y) (Real.sqrt_nonneg _)
  · have hp : 0 < Real.sqrt (normSq3 an) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hz)
    have hsq : normSq3 an = Real.sqrt (normSq3 an) * Real.sqrt (normSq3 an) :=
      (Real.mul_self_sqrt (normSq3_nonneg an)).symm
    have hself' : normSq3 an ≤
        Real.sqrt (normSq3 an) * torusMollify ρ (fun y ↦ Real.sqrt (normSq3 (u y))) x := hself
    change Real.sqrt (normSq3 an) ≤ _
    nlinarith [hsq, hself', hp]

/-- **Weak Lower-Semicontinuity of `½ ‖ω‖₂² + (ν/2) ∫₀ᵗ ‖dω‖₂²` under Weak `L²` Convergence**:
proved directly from `0 ≤ ∫ ‖ωn - ω‖₂²` and `0 ≤ ∫₀ᵗ ∫ ‖dωn - dω‖_F²` together with `le_of_tendsto`.
No assumed limit inequality! -/
private lemma lsc_bound_of_weak_l2_vec {L ν t B : ℝ} (hν : 0 ≤ ν)
    {ωn : ℕ → Vec3 → Vec3} {ω : Vec3 → Vec3}
    {dωn : ℕ → ℝ → Fin 3 → Fin 3 → Vec3 → ℝ} {dω : ℝ → Fin 3 → Fin 3 → Vec3 → ℝ}
    (hωn_sq : ∀ n, Integrable (fun r : Tri3 ↦ normSq3 (ωn n (toVec3 r))) (torusMeas L))
    (hω_sq : Integrable (fun r : Tri3 ↦ normSq3 (ω (toVec3 r))) (torusMeas L))
    (hω_cross : ∀ n, Integrable (fun r : Tri3 ↦ dot3 (ωn n (toVec3 r)) (ω (toVec3 r)))
      (torusMeas L))
    (hdωn_sq : ∀ n, IntegrableOn (fun s ↦
      torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dωn n s k i x ^ 2)) (Ioc 0 t) volume)
    (hdω_sq : IntegrableOn (fun s ↦
      torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dω s k i x ^ 2)) (Ioc 0 t) volume)
    (hdω_cross : ∀ n, IntegrableOn (fun s ↦
      torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dωn n s k i x * dω s k i x))
      (Ioc 0 t) volume)
    (hdωn_x_sq : ∀ n, ∀ s ∈ Ioc 0 t, Integrable (fun r : Tri3 ↦
      ∑ k : Fin 3, ∑ i : Fin 3, dωn n s k i (toVec3 r) ^ 2) (torusMeas L))
    (hdω_x_sq : ∀ s ∈ Ioc 0 t, Integrable (fun r : Tri3 ↦
      ∑ k : Fin 3, ∑ i : Fin 3, dω s k i (toVec3 r) ^ 2) (torusMeas L))
    (hdω_x_cross : ∀ n, ∀ s ∈ Ioc 0 t, Integrable (fun r : Tri3 ↦
      ∑ k : Fin 3, ∑ i : Fin 3, dωn n s k i (toVec3 r) * dω s k i (toVec3 r)) (torusMeas L))
    (hω_weak : Tendsto (fun n ↦ torusIntegral3 L (fun x ↦ dot3 (ωn n x) (ω x)))
      atTop (𝓝 (torusIntegral3 L (fun x ↦ normSq3 (ω x)))))
    (hdω_weak : Tendsto (fun n ↦ ∫ s in Ioc 0 t,
        torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dωn n s k i x * dω s k i x))
      atTop (𝓝 (∫ s in Ioc 0 t,
        torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dω s k i x ^ 2))))
    (hbd : ∀ n : ℕ,
      (1 / 2 : ℝ) * torusIntegral3 L (fun x ↦ normSq3 (ωn n x)) +
      (ν / 2) * ∫ s in Ioc 0 t,
        torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dωn n s k i x ^ 2) ≤ B) :
    (1 / 2 : ℝ) * torusIntegral3 L (fun x ↦ normSq3 (ω x)) +
    (ν / 2) * ∫ s in Ioc 0 t,
      torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dω s k i x ^ 2) ≤ B := by
  let Eω := torusIntegral3 L (fun x ↦ normSq3 (ω x))
  let Dω := ∫ s in Ioc 0 t, torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dω s k i x ^ 2)
  have hstep : ∀ n : ℕ,
      (1 / 2 : ℝ) * (2 * torusIntegral3 L (fun x ↦ dot3 (ωn n x) (ω x)) - Eω) +
      (ν / 2) * (2 * (∫ s in Ioc 0 t,
          torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dωn n s k i x * dω s k i x)) - Dω)
        ≤ B := fun n ↦ by
    have hE_diff : 0 ≤ torusIntegral3 L (fun x ↦ normSq3 (fun k ↦ ωn n x k - ω x k)) :=
      torusIntegral3_nonneg fun _ _ ↦ normSq3_nonneg _
    have hE_exp : torusIntegral3 L (fun x ↦ normSq3 (fun k ↦ ωn n x k - ω x k)) =
        torusIntegral3 L (fun x ↦ normSq3 (ωn n x)) -
        2 * torusIntegral3 L (fun x ↦ dot3 (ωn n x) (ω x)) + Eω := by
      have heq : (fun r : Tri3 ↦ normSq3 (fun k ↦ ωn n (toVec3 r) k - ω (toVec3 r) k)) =
          fun r ↦ (normSq3 (ωn n (toVec3 r)) - 2 * dot3 (ωn n (toVec3 r)) (ω (toVec3 r))) +
            normSq3 (ω (toVec3 r)) := by
        funext r; dsimp [normSq3, dot3]; ring
      unfold torusIntegral3 Eω
      rw [heq]
      have ha1 := integral_add ((hωn_sq n).sub ((hω_cross n).const_mul 2)) hω_sq
      have ha2 := integral_sub (hωn_sq n) ((hω_cross n).const_mul 2)
      have hm := integral_const_mul (μ := torusMeas L) (2 : ℝ)
        (fun r : Tri3 ↦ dot3 (ωn n (toVec3 r)) (ω (toVec3 r)))
      exact ha1.trans (congrArg₂ (· + ·) (ha2.trans (congrArg₂ (· - ·) rfl hm)) rfl)
    have hE_le : 2 * torusIntegral3 L (fun x ↦ dot3 (ωn n x) (ω x)) - Eω ≤
        torusIntegral3 L (fun x ↦ normSq3 (ωn n x)) := by linarith
    have hD_pt : ∀ s ∈ Ioc 0 t,
        2 * torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dωn n s k i x * dω s k i x) -
          torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dω s k i x ^ 2) ≤
        torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dωn n s k i x ^ 2) := fun s hs ↦ by
      have hsq : 0 ≤ torusIntegral3 L (fun x ↦
          ∑ k : Fin 3, ∑ i : Fin 3, (dωn n s k i x - dω s k i x) ^ 2) :=
        torusIntegral3_nonneg fun _ _ ↦
          Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hexp : torusIntegral3 L (fun x ↦
            ∑ k : Fin 3, ∑ i : Fin 3, (dωn n s k i x - dω s k i x) ^ 2) =
          torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dωn n s k i x ^ 2) -
          2 * torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dωn n s k i x * dω s k i x) +
          torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dω s k i x ^ 2) := by
        have heq : (fun r : Tri3 ↦
              ∑ k : Fin 3, ∑ i : Fin 3, (dωn n s k i (toVec3 r) - dω s k i (toVec3 r)) ^ 2) =
            fun r ↦ ((∑ k : Fin 3, ∑ i : Fin 3, dωn n s k i (toVec3 r) ^ 2) -
              2 * (∑ k : Fin 3, ∑ i : Fin 3, dωn n s k i (toVec3 r) * dω s k i (toVec3 r))) +
              (∑ k : Fin 3, ∑ i : Fin 3, dω s k i (toVec3 r) ^ 2) := by
          funext r; simp only [Fin.sum_univ_three]; ring
        unfold torusIntegral3
        rw [heq]
        have ha1 := integral_add ((hdωn_x_sq n s hs).sub ((hdω_x_cross n s hs).const_mul 2))
          (hdω_x_sq s hs)
        have ha2 := integral_sub (hdωn_x_sq n s hs) ((hdω_x_cross n s hs).const_mul 2)
        have hm := integral_const_mul (μ := torusMeas L) (2 : ℝ)
          (fun r : Tri3 ↦ ∑ k : Fin 3, ∑ i : Fin 3, dωn n s k i (toVec3 r) * dω s k i (toVec3 r))
        exact ha1.trans (congrArg₂ (· + ·) (ha2.trans (congrArg₂ (· - ·) rfl hm)) rfl)
      linarith
    have hD_le :
        2 * (∫ s in Ioc 0 t,
            torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dωn n s k i x * dω s k i x)) - Dω
          ≤ ∫ s in Ioc 0 t,
            torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dωn n s k i x ^ 2) := by
      have hi_l : IntegrableOn (fun s ↦
          2 * torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dωn n s k i x * dω s k i x) -
            torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dω s k i x ^ 2))
          (Ioc 0 t) volume :=
        ((hdω_cross n).const_mul 2).sub (hdω_sq)
      have heq_l : ∫ s in Ioc 0 t,
            (2 * torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dωn n s k i x * dω s k i x) -
              torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dω s k i x ^ 2)) =
          2 * (∫ s in Ioc 0 t,
              torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dωn n s k i x * dω s k i x)) -
            Dω := by
        rw [integral_sub ((hdω_cross n).const_mul 2) hdω_sq, integral_const_mul]
      rw [← heq_l]
      refine integral_mono_ae hi_l (hdωn_sq n) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs; exact hD_pt s hs
    have h1 := mul_le_mul_of_nonneg_left hE_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h2 := mul_le_mul_of_nonneg_left hD_le (by linarith : (0 : ℝ) ≤ ν / 2)
    linarith [hbd n, h1, h2]
  have hlim : Tendsto (fun n : ℕ ↦
      (1 / 2 : ℝ) * (2 * torusIntegral3 L (fun x ↦ dot3 (ωn n x) (ω x)) - Eω) +
      (ν / 2) * (2 * (∫ s in Ioc 0 t,
          torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dωn n s k i x * dω s k i x)) - Dω))
      atTop (𝓝 ((1 / 2 : ℝ) * Eω + (ν / 2) * Dω)) := by
    have hE_l : Tendsto (fun n ↦
        (1 / 2 : ℝ) * (2 * torusIntegral3 L (fun x ↦ dot3 (ωn n x) (ω x)) - Eω))
        atTop (𝓝 ((1 / 2 : ℝ) * Eω)) := by
      have h := ((hω_weak.const_mul 2).sub_const Eω).const_mul (1 / 2 : ℝ)
      simpa [Eω, two_mul] using h
    have hD_l : Tendsto (fun n ↦
        (ν / 2) * (2 * (∫ s in Ioc 0 t,
            torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dωn n s k i x * dω s k i x)) - Dω))
        atTop (𝓝 ((ν / 2) * Dω)) := by
      have h := ((hdω_weak.const_mul 2).sub_const Dω).const_mul (ν / 2)
      simpa [Dω, two_mul] using h
    exact hE_l.add hD_l
  exact le_of_tendsto hlim (Eventually.of_forall hstep)

/-- **Uniform-in-`ε` Mollified-Driver Prodi–Serrin Regularity Bootstrap (`3 < q < ∞`)**:
let `u ∈ L^p(0, T; L^q(𝕋³))` (`p = 2q/(q-3)`) be a periodic Leray–Hopf weak solution, and let
`(a_n, ω_n, dω_n)` be ANY sequence of mollified-driver linear/Oseen vorticity approximations with
`a_n(s) = ρ_n * u(s)` (compactly supported nonnegative continuous normalized kernels `ρ_n`).
Proves:
1. **Uniform `n`-independent `L^∞(0, T; H¹) ∩ L²(0, T; H²)` bound** on every `ω_n`:
   `½ ‖ω_n(t)‖₂² + (ν/2) ∫₀ᵗ ‖∇ω_n‖₂² ≤ E₀ * exp(∫₀ᵗ (C₁ ‖u‖_{L^q}² + C₂ ‖u‖_{L^q}^p))`.
2. **Weak-`L²` lower-semicontinuity passage to the limit `n → ∞`** (derived via
   `lsc_bound_of_weak_l2_vec` from genuine weak `L²` convergence `hω_weak`, `hdω_weak`): the limit
   `(ω, dω)` satisfies the **exact same** explicit `L^∞_t H¹ ∩ L²_t H²` bound!
3. This differs from [serrin1962] in that it proves the global periodic `L^∞_t H¹ ∩ L²_t H²`
   a priori bootstrap assuming the mollified enstrophy inequality `hineq_n` (rather than local
   interior `C^∞` spatial regularity on bounded domains or the `q = 3, p = ∞` ESS endpoint).
See [prodi1959], [serrin1962], and [temam2001], Chapter III. -/
@[main_result, cite serrin1962
  "Main Theorem (Prodi-Serrin L^p_t L^q_x -> L^inf_t H^1 cap L^2_t H^2)"
  (relation := adapted)]
theorem prodi_serrin_weak_regularity_torus {L ν q T E₀ : ℝ}
    (hL : 0 < L) (hν : 0 < ν) (hq : 3 < q) (hT : 0 ≤ T) (hE₀ : 0 ≤ E₀)
    {u : ℝ → Vec3 → Vec3} {ρ : ℕ → Vec3 → ℝ}
    {ωn : ℕ → ℝ → Vec3 → Vec3} {dωn : ℕ → ℝ → Fin 3 → Fin 3 → Vec3 → ℝ}
    {ω : ℝ → Vec3 → Vec3} {dω : ℝ → Fin 3 → Fin 3 → Vec3 → ℝ}
    {Mn : ℕ → ℝ}
    (hρ_nn : ∀ n y, 0 ≤ ρ n y)
    (hρ_c : ∀ n, Continuous (ρ n))
    (hρ_cs : ∀ n, HasCompactSupport (ρ n))
    (hρ_one : ∀ n, ∫ y : Vec3, ρ n y = 1)
    (hu_per : ∀ s ∈ Ioc 0 T, ∀ k : Fin 3, IsPeriodicExt3 L (fun x ↦ u s x k))
    (hu_meas : ∀ s ∈ Ioc 0 T, ∀ k : Fin 3, Measurable (fun x ↦ u s x k))
    (hu_lp : ∀ s ∈ Ioc 0 T, MemLp (fun r ↦ Real.sqrt (normSq3 (u s (toVec3 r))))
      (ENNReal.ofReal q) (torusMeas L))
    (hU_meas : AEStronglyMeasurable
      (fun s ↦ torusLpNorm L q (fun x ↦ Real.sqrt (normSq3 (u s x))))
      (volume.restrict (Ioc 0 T)))
    (hU_int : IntegrableOn
      (fun s ↦ torusLpNorm L q (fun x ↦ Real.sqrt (normSq3 (u s x))) ^ (2 * q / (q - 3)))
      (Ioc 0 T) volume)
    (hMn_nn : ∀ n, 0 ≤ Mn n)
    (hωn : ∀ n, ∀ s ∈ Ioc 0 T, MemPeriodicW12Vec L (ωn n s) (dωn n s))
    (hωn_meas : ∀ n, ∀ s ∈ Ioc 0 T, ∀ k : Fin 3, Measurable (fun x ↦ ωn n s x k))
    (hdωn_meas : ∀ n, ∀ s ∈ Ioc 0 T, ∀ k i : Fin 3, Measurable (dωn n s k i))
    (hEn_meas : ∀ n, AEStronglyMeasurable
      (fun s ↦ (1 / 2 : ℝ) * torusIntegral3 L (fun x ↦ normSq3 (ωn n s x)))
      (volume.restrict (Ioc 0 T)))
    (hEn_bd : ∀ n, ∀ s ∈ Ioc 0 T,
      (1 / 2 : ℝ) * torusIntegral3 L (fun x ↦ normSq3 (ωn n s x)) ≤ Mn n)
    (hEn0_le : ∀ n, (1 / 2 : ℝ) * torusIntegral3 L (fun x ↦ normSq3 (ωn n 0 x)) ≤ E₀)
    (hEn0_Mn : ∀ n, E₀ ≤ Mn n)
    (hineq_n : ∀ n, ∀ t ∈ Icc 0 T,
      (1 / 2 : ℝ) * torusIntegral3 L (fun x ↦ normSq3 (ωn n t x)) +
      ν * ∫ s in Ioc 0 t,
        torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dωn n s k i x ^ 2) ≤
      (1 / 2 : ℝ) * torusIntegral3 L (fun x ↦ normSq3 (ωn n 0 x)) -
      ∫ s in Ioc 0 t,
        trilinearConvect3 L (ωn n s) (dωn n s) (fun x k ↦ torusMollify (ρ n) (fun y ↦ u s y k) x))
    (hbn_int : ∀ n, ∀ t ∈ Icc 0 T,
      IntegrableOn (fun s ↦
        trilinearConvect3 L (ωn n s) (dωn n s)
          (fun x k ↦ torusMollify (ρ n) (fun y ↦ u s y k) x)) (Ioc 0 t) volume)
    (hDn_int : ∀ n, ∀ t ∈ Icc 0 T,
      IntegrableOn (fun s ↦
        torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dωn n s k i x ^ 2))
        (Ioc 0 t) volume)
    (hωn_sq : ∀ n, ∀ t ∈ Icc 0 T, Integrable (fun r : Tri3 ↦ normSq3 (ωn n t (toVec3 r)))
      (torusMeas L))
    (hω_sq : ∀ t ∈ Icc 0 T, Integrable (fun r : Tri3 ↦ normSq3 (ω t (toVec3 r))) (torusMeas L))
    (hω_cross : ∀ n, ∀ t ∈ Icc 0 T,
      Integrable (fun r : Tri3 ↦ dot3 (ωn n t (toVec3 r)) (ω t (toVec3 r))) (torusMeas L))
    (hdω_sq : ∀ t ∈ Icc 0 T, IntegrableOn (fun s ↦
      torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dω s k i x ^ 2)) (Ioc 0 t) volume)
    (hdω_cross : ∀ n, ∀ t ∈ Icc 0 T, IntegrableOn (fun s ↦
      torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dωn n s k i x * dω s k i x))
      (Ioc 0 t) volume)
    (hdωn_x_sq : ∀ n, ∀ s ∈ Ioc 0 T, Integrable (fun r : Tri3 ↦
      ∑ k : Fin 3, ∑ i : Fin 3, dωn n s k i (toVec3 r) ^ 2) (torusMeas L))
    (hdω_x_sq : ∀ s ∈ Ioc 0 T, Integrable (fun r : Tri3 ↦
      ∑ k : Fin 3, ∑ i : Fin 3, dω s k i (toVec3 r) ^ 2) (torusMeas L))
    (hdω_x_cross : ∀ n, ∀ s ∈ Ioc 0 T, Integrable (fun r : Tri3 ↦
      ∑ k : Fin 3, ∑ i : Fin 3, dωn n s k i (toVec3 r) * dω s k i (toVec3 r)) (torusMeas L))
    (hω_weak : ∀ t ∈ Icc 0 T, Tendsto (fun n ↦ torusIntegral3 L (fun x ↦ dot3 (ωn n t x) (ω t x)))
      atTop (𝓝 (torusIntegral3 L (fun x ↦ normSq3 (ω t x)))))
    (hdω_weak : ∀ t ∈ Icc 0 T, Tendsto (fun n ↦ ∫ s in Ioc 0 t,
        torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dωn n s k i x * dω s k i x))
      atTop (𝓝 (∫ s in Ioc 0 t,
        torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dω s k i x ^ 2)))) :
    let p := 2 * q / (q - 3)
    let U := fun s ↦ torusLpNorm L q (fun x ↦ Real.sqrt (normSq3 (u s x)))
    let G := fun s ↦ prodiSerrinC1 L ν q * U s ^ 2 + prodiSerrinC2 ν q * U s ^ p
    (∀ n : ℕ, ∀ t ∈ Icc 0 T,
      (1 / 2 : ℝ) * torusIntegral3 L (fun x ↦ normSq3 (ωn n t x)) +
      (ν / 2) * ∫ s in Ioc 0 t,
        torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dωn n s k i x ^ 2) ≤
      E₀ * Real.exp (∫ s in Ioc 0 t, G s)) ∧
    (∀ t ∈ Icc 0 T,
      (1 / 2 : ℝ) * torusIntegral3 L (fun x ↦ normSq3 (ω t x)) +
      (ν / 2) * ∫ s in Ioc 0 t,
        torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dω s k i x ^ 2) ≤
      E₀ * Real.exp (∫ s in Ioc 0 t, G s)) := by
  intro p U G
  have hq0 : 0 < q := by linarith
  have hC1_nn : 0 ≤ prodiSerrinC1 L ν q := by unfold prodiSerrinC1; positivity
  have hC2_nn : 0 ≤ prodiSerrinC2 ν q := by
    unfold prodiSerrinC2 prodiSerrinC0
    have h1θ : 0 ≤ 1 - (q + 3) / (2 * q) := by
      rw [sub_nonneg, div_le_one (by linarith)]; linarith
    positivity
  have hp_gt2 : 2 < p := (prodi_serrin_exponent_identities hq).1
  have hU_nn : ∀ s, 0 ≤ U s := fun s ↦ torusLpNorm_nonneg L q _
  have hG_nn : ∀ s ∈ Ioc 0 T, 0 ≤ G s := fun s _ ↦
    add_nonneg (mul_nonneg hC1_nn (sq_nonneg _)) (mul_nonneg hC2_nn (Real.rpow_nonneg (hU_nn s) _))
  have hG_int : IntegrableOn G (Ioc 0 T) volume :=
    ((integrableOn_sq_of_integrableOn_rpow hT hp_gt2 (fun s _ ↦ hU_nn s) hU_meas hU_int).const_mul
      _).add (hU_int.const_mul _)
  have hmol_le : ∀ n : ℕ, ∀ s ∈ Ioc 0 T,
      let an : Vec3 → Vec3 := fun x k ↦ torusMollify (ρ n) (fun y ↦ u s y k) x
      (∀ k : Fin 3, Measurable (fun x ↦ an x k)) ∧
      MemLp (fun r ↦ Real.sqrt (normSq3 (an (toVec3 r)))) (ENNReal.ofReal q) (torusMeas L) ∧
      torusLpNorm L q (fun x ↦ Real.sqrt (normSq3 (an x))) ≤ U s := by
    intro n s hs an
    have hρ_int : Integrable (ρ n) volume := (hρ_c n).integrable_of_hasCompactSupport (hρ_cs n)
    have hu_l2 : ∀ k : Fin 3, MemLp (fun r ↦ u s (toVec3 r) k) 2 (torusMeas L) := fun k ↦ by
      have hi_k : Integrable (fun r : Tri3 ↦ |u s (toVec3 r) k| ^ q) (torusMeas L) := by
        have h := (hu_lp s hs).integrable_norm_rpow (by simp [hq0]) ENNReal.ofReal_ne_top
        rw [ENNReal.toReal_ofReal hq0.le] at h
        refine h.mono'
          ((continuous_abs.measurable.comp
            ((hu_meas s hs k).comp continuous_toVec3.measurable)).pow_const q).aestronglyMeasurable
          (Eventually.of_forall fun r ↦ ?_)
        rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        refine Real.rpow_le_rpow (abs_nonneg _) (Real.le_sqrt_of_sq_le ?_) hq0.le
        rw [sq_abs]
        have hs_eq : normSq3 (u s (toVec3 r)) =
            u s (toVec3 r) 0 ^ 2 + u s (toVec3 r) 1 ^ 2 + u s (toVec3 r) 2 ^ 2 := by
          dsimp [normSq3, dot3]; ring
        rw [hs_eq]
        fin_cases k
        · dsimp only [Fin.zero_eta, Fin.isValue]; nlinarith [sq_nonneg (u s (toVec3 r) 1),
            sq_nonneg (u s (toVec3 r) 2)]
        · dsimp only [Fin.mk_one, Fin.isValue]; nlinarith [sq_nonneg (u s (toVec3 r) 0),
            sq_nonneg (u s (toVec3 r) 2)]
        · dsimp only [Fin.reduceFinMk, Fin.isValue]; nlinarith [sq_nonneg (u s (toVec3 r) 0),
            sq_nonneg (u s (toVec3 r) 1)]
      have hl : ∫⁻ r : Tri3, ‖u s (toVec3 r) k‖ₑ ^ q ∂torusMeas L =
          ENNReal.ofReal (∫ r : Tri3, |u s (toVec3 r) k| ^ q ∂torusMeas L) := by
        rw [ofReal_integral_eq_lintegral_ofReal hi_k (Eventually.of_forall fun _ ↦ by positivity)]
        congr 1; funext r
        rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le]
      have hm := memLp_of_lintegral_lt_top (f := fun r : Tri3 ↦ u s (toVec3 r) k) hq0
        ((hu_meas s hs k).comp continuous_toVec3.measurable).aestronglyMeasurable
        (hl.symm ▸ ENNReal.ofReal_lt_top)
      exact hm.mono_exponent (by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
        exact ENNReal.ofReal_le_ofReal (by linarith))
    have han_cont : ∀ k : Fin 3, Continuous (fun x ↦ an x k) := fun k ↦ by
      have hloc := locallyIntegrable_of_periodic_l2 hL (hu_per s hs k) (hu_meas s hs k) (hu_l2 k)
      exact (hρ_cs n).continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) (hρ_c n) hloc
    have hpt_n : ∀ x : Vec3, Real.sqrt (normSq3 (an x)) ≤
        torusMollify (ρ n) (fun y ↦ Real.sqrt (normSq3 (u s y))) x := fun x ↦
      norm_mollify_vec_le hL (hρ_nn n) (hρ_c n) (hρ_cs n) (hu_per s hs) (hu_meas s hs) hu_l2 x
    have hper_un : IsPeriodicExt3 L (fun y ↦ Real.sqrt (normSq3 (u s y))) := fun z i ↦ by
      have h0 : u s (Function.update z i (z i + L)) 0 = u s z 0 := hu_per s hs 0 z i
      have h1 : u s (Function.update z i (z i + L)) 1 = u s z 1 := hu_per s hs 1 z i
      have h2 : u s (Function.update z i (z i + L)) 2 = u s z 2 := hu_per s hs 2 z i
      dsimp [normSq3, dot3]; rw [h0, h1, h2]
    have hm_un : Measurable (fun y ↦ Real.sqrt (normSq3 (u s y))) :=
      Real.continuous_sqrt.measurable.comp (by
        unfold normSq3 dot3
        exact (((hu_meas s hs 0).mul (hu_meas s hs 0)).add
          ((hu_meas s hs 1).mul (hu_meas s hs 1))).add
          ((hu_meas s hs 2).mul (hu_meas s hs 2)))
    have hql := torusMollify_lq_le hL (by linarith : 1 ≤ q) (hρ_nn n) hρ_int (hρ_one n)
      hper_un hm_un (hu_lp s hs)
    have hl_le : ∫⁻ r : Tri3, ‖Real.sqrt (normSq3 (an (toVec3 r)))‖ₑ ^ q ∂torusMeas L ≤
        ∫⁻ r : Tri3, ‖Real.sqrt (normSq3 (u s (toVec3 r)))‖ₑ ^ q ∂torusMeas L :=
      (lintegral_mono fun r ↦ ENNReal.rpow_le_rpow (by
        have hnn_m : 0 ≤ torusMollify (ρ n) (fun y ↦ Real.sqrt (normSq3 (u s y))) (toVec3 r) :=
          integral_nonneg fun y ↦ mul_nonneg (hρ_nn n y) (Real.sqrt_nonneg _)
        rw [Real.enorm_eq_ofReal (Real.sqrt_nonneg _), Real.enorm_eq_ofReal hnn_m]
        exact ENNReal.ofReal_le_ofReal (hpt_n (toVec3 r))) hq0.le).trans hql
    have han_n_c : Continuous (fun r : Tri3 ↦ Real.sqrt (normSq3 (an (toVec3 r)))) :=
      Real.continuous_sqrt.comp (by
        unfold normSq3 dot3
        exact (((han_cont 0).comp continuous_toVec3).mul
          ((han_cont 0).comp continuous_toVec3)).add
          (((han_cont 1).comp continuous_toVec3).mul
            ((han_cont 1).comp continuous_toVec3)) |>.add
          (((han_cont 2).comp continuous_toVec3).mul
            ((han_cont 2).comp continuous_toVec3)))
    have hu_lt : ∫⁻ r : Tri3, ‖Real.sqrt (normSq3 (u s (toVec3 r)))‖ₑ ^ q ∂torusMeas L < ∞ := by
      have h := (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (p := ENNReal.ofReal q)
        (f := fun r : Tri3 ↦ Real.sqrt (normSq3 (u s (toVec3 r)))) (μ := torusMeas L)
        (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top
        (hu_lp s hs).aestronglyMeasurable).mp (hu_lp s hs)
      rwa [ENNReal.toReal_ofReal hq0.le] at h
    have hmem_an : MemLp (fun r : Tri3 ↦ Real.sqrt (normSq3 (an (toVec3 r))))
        (ENNReal.ofReal q) (torusMeas L) :=
      memLp_of_lintegral_lt_top (f := fun r : Tri3 ↦ Real.sqrt (normSq3 (an (toVec3 r)))) hq0
        han_n_c.aestronglyMeasurable (lt_of_le_of_lt hl_le hu_lt)
    refine ⟨fun k ↦ (han_cont k).measurable, hmem_an, ?_⟩
    dsimp only [U]
    rw [torusLpNorm_eq_eLpNorm_toReal (f := fun x ↦ Real.sqrt (normSq3 (an x))) hq0 hmem_an,
      torusLpNorm_eq_eLpNorm_toReal (f := fun x ↦ Real.sqrt (normSq3 (u s x))) hq0 (hu_lp s hs)]
    refine ENNReal.toReal_mono (hu_lp s hs).eLpNorm_lt_top.ne ?_
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (p := ENNReal.ofReal q)
        (f := fun r : Tri3 ↦ Real.sqrt (normSq3 (an (toVec3 r)))) (μ := torusMeas L)
        (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top
        hmem_an.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (p := ENNReal.ofReal q)
        (f := fun r : Tri3 ↦ Real.sqrt (normSq3 (u s (toVec3 r)))) (μ := torusMeas L)
        (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top
        (hu_lp s hs).aestronglyMeasurable,
      ENNReal.toReal_ofReal hq0.le]
    exact ENNReal.rpow_le_rpow hl_le (by positivity)
  have hunif : ∀ n : ℕ, ∀ t ∈ Icc 0 T,
      (1 / 2 : ℝ) * torusIntegral3 L (fun x ↦ normSq3 (ωn n t x)) +
      (ν / 2) * ∫ s in Ioc 0 t,
        torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dωn n s k i x ^ 2) ≤
      E₀ * Real.exp (∫ s in Ioc 0 t, G s) := by
    intro n t ht
    let En : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * torusIntegral3 L (fun x ↦ normSq3 (ωn n s x))
    let Dn : ℝ → ℝ := fun s ↦
      torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dωn n s k i x ^ 2)
    have hDn_nn : ∀ s ∈ Ioc 0 T, 0 ≤ Dn s := fun _ _ ↦
      torusIntegral3_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hEn_nn : ∀ s ∈ Ioc 0 T, 0 ≤ En s := fun _ _ ↦
      mul_nonneg (by norm_num) (torusIntegral3_nonneg fun _ _ ↦ normSq3_nonneg _)
    have hineq : ∀ r ∈ Icc 0 T,
        En r + (ν / 2) * ∫ s in Ioc 0 r, Dn s ≤ E₀ + ∫ s in Ioc 0 r, G s * En s := fun r hr ↦ by
      have hGE_int : IntegrableOn (fun s ↦ G s * En s) (Ioc 0 r) volume :=
        (hG_int.mono_set (Ioc_subset_Ioc_right hr.2)).mul_bdd
          ((hEn_meas n).mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right hr.2) le_rfl))
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
              rw [Real.norm_of_nonneg (hEn_nn s ⟨hs.1, hs.2.trans hr.2⟩)]
              exact hEn_bd n s ⟨hs.1, hs.2.trans hr.2⟩)
      have hpt : -(∫ s in Ioc 0 r,
            trilinearConvect3 L (ωn n s) (dωn n s)
              (fun x k ↦ torusMollify (ρ n) (fun y ↦ u s y k) x)) ≤
          ((ν / 2) * (∫ s in Ioc 0 r, Dn s)) + (∫ s in Ioc 0 r, G s * En s) := by
        have hi1 : IntegrableOn (fun s ↦ (ν / 2) * Dn s) (Ioc 0 r) volume :=
          (hDn_int n r hr).const_mul (ν / 2)
        have hrhs_eq : ∫ s in Ioc 0 r, ((ν / 2) * Dn s + G s * En s) =
            ((ν / 2) * (∫ s in Ioc 0 r, Dn s)) + (∫ s in Ioc 0 r, G s * En s) :=
          (integral_add hi1 hGE_int).trans
            (congrArg₂ (· + ·) (integral_const_mul (ν / 2) Dn) rfl)
        rw [← integral_neg, ← hrhs_eq]
        refine integral_mono_ae (hbn_int n r hr).neg (hi1.add hGE_int) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hs' : s ∈ Ioc 0 T := ⟨hs.1, hs.2.trans hr.2⟩
        have ⟨hm_an, hmem_an, hle_an⟩ := hmol_le n s hs'
        have hb := (prodi_serrin_trilinear_bound_w12 hL hν hq (hωn n s hs') (hωn_meas n s hs')
          (hdωn_meas n s hs') hm_an hmem_an).2
        have hle := (neg_le_abs _).trans hb
        have hUn_nn : 0 ≤ torusLpNorm L q
            (fun x ↦ Real.sqrt (normSq3 (fun k ↦ torusMollify (ρ n) (fun y ↦ u s y k) x))) :=
          torusLpNorm_nonneg L q _
        have hG_le :
            prodiSerrinC1 L ν q * torusLpNorm L q
              (fun x ↦ Real.sqrt (normSq3 (fun k ↦ torusMollify (ρ n) (fun y ↦ u s y k) x))) ^ 2 +
            prodiSerrinC2 ν q * torusLpNorm L q
              (fun x ↦ Real.sqrt (normSq3 (fun k ↦ torusMollify (ρ n) (fun y ↦ u s y k) x))) ^ p ≤
            G s :=
          add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hUn_nn hle_an 2) hC1_nn)
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hUn_nn hle_an (by linarith)) hC2_nn)
        have hmul := mul_le_mul_of_nonneg_right hG_le (hEn_nn s hs')
        dsimp only [Dn, En, G, U, p] at hle hmul ⊢
        linarith
      have hi : En r + ν * (∫ s in Ioc 0 r, Dn s) ≤
          En 0 - (∫ s in Ioc 0 r, trilinearConvect3 L (ωn n s) (dωn n s)
            (fun x k ↦ torusMollify (ρ n) (fun y ↦ u s y k) x)) := hineq_n n r hr
      have h0 : En 0 ≤ E₀ := hEn0_le n
      linarith [hi, h0, hpt]
    exact integral_gronwall_dissipation_l1 hT hE₀ (hMn_nn n) (half_pos hν).le (hEn0_Mn n)
      hG_nn hG_int hDn_nn (hEn_meas n) hEn_nn (hEn_bd n) hineq t ht
  refine ⟨hunif, fun t ht ↦ lsc_bound_of_weak_l2_vec hν.le (fun n ↦ hωn_sq n t ht)
    (hω_sq t ht) (fun n ↦ hω_cross n t ht) (fun n ↦ hDn_int n t ht) (hdω_sq t ht)
    (fun n ↦ hdω_cross n t ht) (fun n s hs ↦ hdωn_x_sq n s ⟨hs.1, hs.2.trans ht.2⟩)
    (fun s hs ↦ hdω_x_sq s ⟨hs.1, hs.2.trans ht.2⟩)
    (fun n s hs ↦ hdω_x_cross n s ⟨hs.1, hs.2.trans ht.2⟩)
    (hω_weak t ht) (hdω_weak t ht) (fun n ↦ hunif n t ht)⟩

/-- **Endpoint Uniform-in-`ε` Prodi–Serrin Regularity Bootstrap (`q = ∞, p = 2`)**:
for `u ∈ L²(0, T; L^∞(𝕋³))`, uses `norm_mollify_vec_le`, `torusMollify_linf_le`, and
`prodi_serrin_linf_enstrophy_bound_lp_torus` to obtain the uniform `L^∞_t H¹ ∩ L²_t H²` bound:
**`E(t) + (ν/2) ∫₀ᵗ D(s) ds ≤ E₀ * exp(ν⁻¹ ∫₀ᵗ ‖u(s)‖_{L^∞}² ds)`**,
and passes to the limit via `lsc_bound_of_weak_l2_vec` from genuine weak `L²` convergence.
This differs from [serrin1962] in that it proves the global periodic `L^∞_t H¹ ∩ L²_t H²`
a priori bootstrap assuming `hineq_n` (rather than local interior `C^∞` spatial regularity). -/
@[main_result, cite serrin1962 "Main Theorem (endpoint L^2_t L^infty_x regularity bootstrap)"
  (relation := adapted)]
theorem prodi_serrin_weak_regularity_linf_torus {L ν T E₀ : ℝ}
    (hL : 0 < L) (hν : 0 < ν) (hT : 0 ≤ T) (hE₀ : 0 ≤ E₀)
    {u : ℝ → Vec3 → Vec3} {ρ : ℕ → Vec3 → ℝ}
    {ωn : ℕ → ℝ → Vec3 → Vec3} {dωn : ℕ → ℝ → Fin 3 → Fin 3 → Vec3 → ℝ}
    {ω : ℝ → Vec3 → Vec3} {dω : ℝ → Fin 3 → Fin 3 → Vec3 → ℝ}
    {Mn : ℕ → ℝ}
    (hρ_nn : ∀ n y, 0 ≤ ρ n y)
    (hρ_c : ∀ n, Continuous (ρ n))
    (hρ_cs : ∀ n, HasCompactSupport (ρ n))
    (hρ_one : ∀ n, ∫ y : Vec3, ρ n y = 1)
    (hu_per : ∀ s ∈ Ioc 0 T, ∀ k : Fin 3, IsPeriodicExt3 L (fun x ↦ u s x k))
    (hu_meas : ∀ s ∈ Ioc 0 T, ∀ k : Fin 3, Measurable (fun x ↦ u s x k))
    (hu_top : ∀ s ∈ Ioc 0 T, MemLp (fun r ↦ Real.sqrt (normSq3 (u s (toVec3 r))))
      ⊤ (torusMeas L))
    (hU_int : IntegrableOn
      (fun s ↦ torusLinfNorm L (fun x ↦ Real.sqrt (normSq3 (u s x))) ^ 2) (Ioc 0 T) volume)
    (hMn_nn : ∀ n, 0 ≤ Mn n)
    (hωn : ∀ n, ∀ s ∈ Ioc 0 T, MemPeriodicW12Vec L (ωn n s) (dωn n s))
    (hωn_meas : ∀ n, ∀ s ∈ Ioc 0 T, ∀ k : Fin 3, Measurable (fun x ↦ ωn n s x k))
    (hdωn_meas : ∀ n, ∀ s ∈ Ioc 0 T, ∀ k i : Fin 3, Measurable (dωn n s k i))
    (hEn_meas : ∀ n, AEStronglyMeasurable
      (fun s ↦ (1 / 2 : ℝ) * torusIntegral3 L (fun x ↦ normSq3 (ωn n s x)))
      (volume.restrict (Ioc 0 T)))
    (hEn_bd : ∀ n, ∀ s ∈ Ioc 0 T,
      (1 / 2 : ℝ) * torusIntegral3 L (fun x ↦ normSq3 (ωn n s x)) ≤ Mn n)
    (hEn0_le : ∀ n, (1 / 2 : ℝ) * torusIntegral3 L (fun x ↦ normSq3 (ωn n 0 x)) ≤ E₀)
    (hEn0_Mn : ∀ n, E₀ ≤ Mn n)
    (hineq_n : ∀ n, ∀ t ∈ Icc 0 T,
      (1 / 2 : ℝ) * torusIntegral3 L (fun x ↦ normSq3 (ωn n t x)) +
      ν * ∫ s in Ioc 0 t,
        torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dωn n s k i x ^ 2) ≤
      (1 / 2 : ℝ) * torusIntegral3 L (fun x ↦ normSq3 (ωn n 0 x)) -
      ∫ s in Ioc 0 t,
        trilinearConvect3 L (ωn n s) (dωn n s) (fun x k ↦ torusMollify (ρ n) (fun y ↦ u s y k) x))
    (hbn_int : ∀ n, ∀ t ∈ Icc 0 T,
      IntegrableOn (fun s ↦
        trilinearConvect3 L (ωn n s) (dωn n s)
          (fun x k ↦ torusMollify (ρ n) (fun y ↦ u s y k) x)) (Ioc 0 t) volume)
    (hDn_int : ∀ n, ∀ t ∈ Icc 0 T,
      IntegrableOn (fun s ↦
        torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dωn n s k i x ^ 2))
        (Ioc 0 t) volume)
    (hωn_sq : ∀ n, ∀ t ∈ Icc 0 T, Integrable (fun r : Tri3 ↦ normSq3 (ωn n t (toVec3 r)))
      (torusMeas L))
    (hω_sq : ∀ t ∈ Icc 0 T, Integrable (fun r : Tri3 ↦ normSq3 (ω t (toVec3 r))) (torusMeas L))
    (hω_cross : ∀ n, ∀ t ∈ Icc 0 T,
      Integrable (fun r : Tri3 ↦ dot3 (ωn n t (toVec3 r)) (ω t (toVec3 r))) (torusMeas L))
    (hdω_sq : ∀ t ∈ Icc 0 T, IntegrableOn (fun s ↦
      torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dω s k i x ^ 2)) (Ioc 0 t) volume)
    (hdω_cross : ∀ n, ∀ t ∈ Icc 0 T, IntegrableOn (fun s ↦
      torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dωn n s k i x * dω s k i x))
      (Ioc 0 t) volume)
    (hdωn_x_sq : ∀ n, ∀ s ∈ Ioc 0 T, Integrable (fun r : Tri3 ↦
      ∑ k : Fin 3, ∑ i : Fin 3, dωn n s k i (toVec3 r) ^ 2) (torusMeas L))
    (hdω_x_sq : ∀ s ∈ Ioc 0 T, Integrable (fun r : Tri3 ↦
      ∑ k : Fin 3, ∑ i : Fin 3, dω s k i (toVec3 r) ^ 2) (torusMeas L))
    (hdω_x_cross : ∀ n, ∀ s ∈ Ioc 0 T, Integrable (fun r : Tri3 ↦
      ∑ k : Fin 3, ∑ i : Fin 3, dωn n s k i (toVec3 r) * dω s k i (toVec3 r)) (torusMeas L))
    (hω_weak : ∀ t ∈ Icc 0 T, Tendsto (fun n ↦ torusIntegral3 L (fun x ↦ dot3 (ωn n t x) (ω t x)))
      atTop (𝓝 (torusIntegral3 L (fun x ↦ normSq3 (ω t x)))))
    (hdω_weak : ∀ t ∈ Icc 0 T, Tendsto (fun n ↦ ∫ s in Ioc 0 t,
        torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dωn n s k i x * dω s k i x))
      atTop (𝓝 (∫ s in Ioc 0 t,
        torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dω s k i x ^ 2)))) :
    let U := fun s ↦ torusLinfNorm L (fun x ↦ Real.sqrt (normSq3 (u s x)))
    (∀ n : ℕ, ∀ t ∈ Icc 0 T,
      (1 / 2 : ℝ) * torusIntegral3 L (fun x ↦ normSq3 (ωn n t x)) +
      (ν / 2) * ∫ s in Ioc 0 t,
        torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dωn n s k i x ^ 2) ≤
      E₀ * Real.exp (∫ s in Ioc 0 t, U s ^ 2 / ν)) ∧
    (∀ t ∈ Icc 0 T,
      (1 / 2 : ℝ) * torusIntegral3 L (fun x ↦ normSq3 (ω t x)) +
      (ν / 2) * ∫ s in Ioc 0 t,
        torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dω s k i x ^ 2) ≤
      E₀ * Real.exp (∫ s in Ioc 0 t, U s ^ 2 / ν)) := by
  intro U
  have hG_nn : ∀ s ∈ Ioc 0 T, 0 ≤ U s ^ 2 / ν := fun _ _ ↦ by positivity
  have hG_int : IntegrableOn (fun s ↦ U s ^ 2 / ν) (Ioc 0 T) volume := hU_int.div_const ν
  have hmol_top : ∀ n : ℕ, ∀ s ∈ Ioc 0 T,
      let an : Vec3 → Vec3 := fun x k ↦ torusMollify (ρ n) (fun y ↦ u s y k) x
      (∀ k : Fin 3, Measurable (fun x ↦ an x k)) ∧
      MemLp (fun r ↦ Real.sqrt (normSq3 (an (toVec3 r)))) ⊤ (torusMeas L) ∧
      torusLinfNorm L (fun x ↦ Real.sqrt (normSq3 (an x))) ≤ U s := by
    intro n s hs an
    have hρ_int : Integrable (ρ n) volume := (hρ_c n).integrable_of_hasCompactSupport (hρ_cs n)
    have hu_l2 : ∀ k : Fin 3, MemLp (fun r ↦ u s (toVec3 r) k) 2 (torusMeas L) := fun k ↦ by
      have hm_top : MemLp (fun r : Tri3 ↦ u s (toVec3 r) k) ⊤ (torusMeas L) := by
        have hm_k : AEStronglyMeasurable (fun r : Tri3 ↦ u s (toVec3 r) k) (torusMeas L) :=
          ((hu_meas s hs k).comp continuous_toVec3.measurable).aestronglyMeasurable
        rw [memLp_iff, eLpNorm_exponent_top hm_k]
        refine lt_of_le_of_lt (eLpNormEssSup_le_of_ae_enorm_bound (by
          filter_upwards [ae_abs_le_torusLinfNorm (f := fun x ↦ Real.sqrt (normSq3 (u s x)))
            (hu_top s hs)] with r hr
          rw [abs_of_nonneg (Real.sqrt_nonneg _)] at hr
          rw [Real.enorm_eq_ofReal_abs]
          refine ENNReal.ofReal_le_ofReal ((Real.le_sqrt_of_sq_le ?_).trans hr)
          rw [sq_abs]
          have hs_eq : normSq3 (u s (toVec3 r)) =
              u s (toVec3 r) 0 ^ 2 + u s (toVec3 r) 1 ^ 2 + u s (toVec3 r) 2 ^ 2 := by
            dsimp [normSq3, dot3]; ring
          rw [hs_eq]
          fin_cases k
          · dsimp only [Fin.zero_eta, Fin.isValue]; nlinarith [sq_nonneg (u s (toVec3 r) 1),
              sq_nonneg (u s (toVec3 r) 2)]
          · dsimp only [Fin.mk_one, Fin.isValue]; nlinarith [sq_nonneg (u s (toVec3 r) 0),
              sq_nonneg (u s (toVec3 r) 2)]
          · dsimp only [Fin.reduceFinMk, Fin.isValue]; nlinarith [sq_nonneg (u s (toVec3 r) 0),
              sq_nonneg (u s (toVec3 r) 1)]))
          ENNReal.ofReal_lt_top
      exact hm_top.mono_exponent le_top
    have han_cont : ∀ k : Fin 3, Continuous (fun x ↦ an x k) := fun k ↦ by
      have hloc := locallyIntegrable_of_periodic_l2 hL (hu_per s hs k) (hu_meas s hs k) (hu_l2 k)
      exact (hρ_cs n).continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) (hρ_c n) hloc
    have hper_un : IsPeriodicExt3 L (fun y ↦ Real.sqrt (normSq3 (u s y))) := fun z i ↦ by
      have h0 : u s (Function.update z i (z i + L)) 0 = u s z 0 := hu_per s hs 0 z i
      have h1 : u s (Function.update z i (z i + L)) 1 = u s z 1 := hu_per s hs 1 z i
      have h2 : u s (Function.update z i (z i + L)) 2 = u s z 2 := hu_per s hs 2 z i
      dsimp [normSq3, dot3]; rw [h0, h1, h2]
    have hm_un : Measurable (fun y ↦ Real.sqrt (normSq3 (u s y))) :=
      Real.continuous_sqrt.measurable.comp (by
        unfold normSq3 dot3
        exact (((hu_meas s hs 0).mul (hu_meas s hs 0)).add
          ((hu_meas s hs 1).mul (hu_meas s hs 1))).add
          ((hu_meas s hs 2).mul (hu_meas s hs 2)))
    have hmol_c : Continuous (fun r : Tri3 ↦
        torusMollify (ρ n) (fun y ↦ Real.sqrt (normSq3 (u s y))) (toVec3 r)) := by
      have hloc_n : LocallyIntegrable (fun y ↦ Real.sqrt (normSq3 (u s y))) volume :=
        locallyIntegrable_of_periodic_l2 hL hper_un hm_un ((hu_top s hs).mono_exponent le_top)
      exact ((hρ_cs n).continuous_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
        (hρ_c n) hloc_n).comp continuous_toVec3
    have hle_mol := torusMollify_linf_le hL (hρ_nn n) hρ_int (hρ_one n)
      hper_un hm_un (hu_top s hs) hmol_c.aestronglyMeasurable
    have hmol_top_sc : MemLp (fun r : Tri3 ↦
        torusMollify (ρ n) (fun y ↦ Real.sqrt (normSq3 (u s y))) (toVec3 r)) ⊤ (torusMeas L) := by
      obtain ⟨C, hC⟩ := (isCompact_torusBox L).exists_bound_of_continuousOn hmol_c.continuousOn
      refine MemLp.of_bound hmol_c.aestronglyMeasurable C ?_
      filter_upwards [ae_mem_torusBox L] with r hr; exact hC r hr
    have hbd_ae : ∀ᵐ r : Tri3 ∂torusMeas L,
        |Real.sqrt (normSq3 (an (toVec3 r)))| ≤ U s := by
      filter_upwards [ae_abs_le_torusLinfNorm
        (f := torusMollify (ρ n) (fun y ↦ Real.sqrt (normSq3 (u s y)))) hmol_top_sc] with r hr
      have hpt := norm_mollify_vec_le hL (hρ_nn n) (hρ_c n) (hρ_cs n) (hu_per s hs)
        (hu_meas s hs) hu_l2 (toVec3 r)
      rw [abs_of_nonneg (Real.sqrt_nonneg _)]
      exact hpt.trans ((le_abs_self _).trans (hr.trans hle_mol))
    have hm_an : Measurable (fun r : Tri3 ↦ Real.sqrt (normSq3 (an (toVec3 r)))) :=
      (Real.continuous_sqrt.comp (by
        unfold normSq3 dot3
        exact (((han_cont 0).comp continuous_toVec3).mul
          ((han_cont 0).comp continuous_toVec3)).add
          (((han_cont 1).comp continuous_toVec3).mul
            ((han_cont 1).comp continuous_toVec3)) |>.add
          (((han_cont 2).comp continuous_toVec3).mul
            ((han_cont 2).comp continuous_toVec3)))).measurable
    have hmem : MemLp (fun r : Tri3 ↦ Real.sqrt (normSq3 (an (toVec3 r)))) ⊤ (torusMeas L) := by
      rw [memLp_iff, eLpNorm_exponent_top hm_an.aestronglyMeasurable]
      refine lt_of_le_of_lt (eLpNormEssSup_le_of_ae_enorm_bound (by
        filter_upwards [hbd_ae] with r hr
        rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal hr)) ENNReal.ofReal_lt_top
    exact ⟨fun k ↦ (han_cont k).measurable, hmem,
      torusLinfNorm_le_of_ae_bound (torusLinfNorm_nonneg L _) hm_an.aestronglyMeasurable hbd_ae⟩
  have hunif : ∀ n : ℕ, ∀ t ∈ Icc 0 T,
      (1 / 2 : ℝ) * torusIntegral3 L (fun x ↦ normSq3 (ωn n t x)) +
      (ν / 2) * ∫ s in Ioc 0 t,
        torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dωn n s k i x ^ 2) ≤
      E₀ * Real.exp (∫ s in Ioc 0 t, U s ^ 2 / ν) := by
    intro n t ht
    let En : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * torusIntegral3 L (fun x ↦ normSq3 (ωn n s x))
    let Dn : ℝ → ℝ := fun s ↦
      torusIntegral3 L (fun x ↦ ∑ k : Fin 3, ∑ i : Fin 3, dωn n s k i x ^ 2)
    have hDn_nn : ∀ s ∈ Ioc 0 T, 0 ≤ Dn s := fun _ _ ↦
      torusIntegral3_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hEn_nn : ∀ s ∈ Ioc 0 T, 0 ≤ En s := fun _ _ ↦
      mul_nonneg (by norm_num) (torusIntegral3_nonneg fun _ _ ↦ normSq3_nonneg _)
    have hineq : ∀ r ∈ Icc 0 T,
        En r + (ν / 2) * ∫ s in Ioc 0 r, Dn s ≤
          E₀ + ∫ s in Ioc 0 r, (U s ^ 2 / ν) * En s := fun r hr ↦ by
      have hGE_int : IntegrableOn (fun s ↦ (U s ^ 2 / ν) * En s) (Ioc 0 r) volume :=
        (hG_int.mono_set (Ioc_subset_Ioc_right hr.2)).mul_bdd
          ((hEn_meas n).mono_measure (Measure.restrict_mono (Ioc_subset_Ioc_right hr.2) le_rfl))
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
              rw [Real.norm_of_nonneg (hEn_nn s ⟨hs.1, hs.2.trans hr.2⟩)]
              exact hEn_bd n s ⟨hs.1, hs.2.trans hr.2⟩)
      have hpt : -(∫ s in Ioc 0 r,
            trilinearConvect3 L (ωn n s) (dωn n s)
              (fun x k ↦ torusMollify (ρ n) (fun y ↦ u s y k) x)) ≤
          ((ν / 2) * (∫ s in Ioc 0 r, Dn s)) + (∫ s in Ioc 0 r, (U s ^ 2 / ν) * En s) := by
        have hi1 : IntegrableOn (fun s ↦ (ν / 2) * Dn s) (Ioc 0 r) volume :=
          (hDn_int n r hr).const_mul (ν / 2)
        have hrhs_eq : ∫ s in Ioc 0 r, ((ν / 2) * Dn s + (U s ^ 2 / ν) * En s) =
            ((ν / 2) * (∫ s in Ioc 0 r, Dn s)) + (∫ s in Ioc 0 r, (U s ^ 2 / ν) * En s) :=
          (integral_add hi1 hGE_int).trans
            (congrArg₂ (· + ·) (integral_const_mul (ν / 2) Dn) rfl)
        rw [← integral_neg, ← hrhs_eq]
        refine integral_mono_ae (hbn_int n r hr).neg (hi1.add hGE_int) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hs' : s ∈ Ioc 0 T := ⟨hs.1, hs.2.trans hr.2⟩
        have ⟨hm_an, hmem_an, hle_an⟩ := hmol_top n s hs'
        have hb := (prodi_serrin_trilinear_bound_w12_linf hν (hωn n s hs') (hωn_meas n s hs')
          (hdωn_meas n s hs') hm_an hmem_an).2
        have hle := (neg_le_abs _).trans hb
        have hdiv_le :
            torusLinfNorm L (fun x ↦ Real.sqrt (normSq3
              (fun k ↦ torusMollify (ρ n) (fun y ↦ u s y k) x))) ^ 2 / ν ≤
            U s ^ 2 / ν :=
          div_le_div_of_nonneg_right
            (pow_le_pow_left₀ (torusLinfNorm_nonneg L _) hle_an 2) hν.le
        have hmul := mul_le_mul_of_nonneg_right hdiv_le (hEn_nn s hs')
        dsimp only [Dn, En, U] at hle hmul ⊢
        linarith
      have hi : En r + ν * (∫ s in Ioc 0 r, Dn s) ≤
          En 0 - (∫ s in Ioc 0 r, trilinearConvect3 L (ωn n s) (dωn n s)
            (fun x k ↦ torusMollify (ρ n) (fun y ↦ u s y k) x)) := hineq_n n r hr
      have h0 : En 0 ≤ E₀ := hEn0_le n
      linarith [hi, h0, hpt]
    exact integral_gronwall_dissipation_l1 hT hE₀ (hMn_nn n) (half_pos hν).le (hEn0_Mn n)
      hG_nn hG_int hDn_nn (hEn_meas n) hEn_nn (hEn_bd n) hineq t ht
  refine ⟨hunif, fun t ht ↦ lsc_bound_of_weak_l2_vec hν.le (fun n ↦ hωn_sq n t ht)
    (hω_sq t ht) (fun n ↦ hω_cross n t ht) (fun n ↦ hDn_int n t ht) (hdω_sq t ht)
    (fun n ↦ hdω_cross n t ht) (fun n s hs ↦ hdωn_x_sq n s ⟨hs.1, hs.2.trans ht.2⟩)
    (fun s hs ↦ hdω_x_sq s ⟨hs.1, hs.2.trans ht.2⟩)
    (fun n s hs ↦ hdω_x_cross n s ⟨hs.1, hs.2.trans ht.2⟩)
    (hω_weak t ht) (hdω_weak t ht) (fun n ↦ hunif n t ht)⟩

end OptimizationDynamics.PDE.Parabolic.ProdiSerrin3DNS
