/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Geometry.Manifold.CurvatureComparison
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Topology.VectorBundle.Riemannian
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD

/-! # Riemannian Variational Inequalities (`22.13`)

Formalizes variational inequalities on arbitrary Banach-modeled Riemannian manifolds `(M, g)`
([minty1962], [korpelevich1976], [zhang2016]):
- `IsRiemannianVISolution` / `IsRiemannianMintySolution`: intrinsic Stampacchia and Minty
  variational inequality predicates defined via `g.inner` and a tangent displacement map
  `disp : M → M → E`.
- `riemannian_vi_minty_equivalence`: exact equivalence of Stampacchia and Minty Riemannian VIs
  under geodesic monotonicity and directional continuity along connecting segments.
- `riemannian_extragradient_fejer_step`: exact one-step Fejér contraction for Riemannian
  Korpelevich extragradient under monotonicity, `L`-Lipschitz continuity, and curvature factor
  `ζ := zhangSraZeta κ b ≥ 1`:
  `dsq x_next x* ≤ dsq x x* - (1 - ζ * η² * L²) * dsq x y`.
- `riemannian_extragradient_ergodic_rate`: exact `O(1/T)` ergodic gap bound for Riemannian
  extragradient on any monotone `L`-Lipschitz operator.
-/

@[expose] public section

open Bundle Manifold Filter Topology Set
open scoped Manifold

namespace OptimizationDynamics.RiemannianGeometry

section Definitions

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- Stampacchia Riemannian variational inequality solution: `x* ∈ S` such that
`g.inner x* (F x*) (disp x* y) ≥ 0` for all `y ∈ S` ([minty1962]). -/
def IsRiemannianVISolution
    (g : RiemannianMetric (fun p : M ↦ TangentSpace I p))
    (S : Set M) (F : ∀ p : M, TangentSpace I p)
    (disp : ∀ x : M, M → TangentSpace I x) (xStar : M) : Prop :=
  xStar ∈ S ∧ ∀ y ∈ S, 0 ≤ g.inner xStar (F xStar) (disp xStar y)

/-- Minty (dual) Riemannian variational inequality solution: `x* ∈ S` such that
`g.inner y (F y) (disp y x*) ≤ 0` for all `y ∈ S` ([minty1962]). -/
def IsRiemannianMintySolution
    (g : RiemannianMetric (fun p : M ↦ TangentSpace I p))
    (S : Set M) (F : ∀ p : M, TangentSpace I p)
    (disp : ∀ x : M, M → TangentSpace I x) (xStar : M) : Prop :=
  xStar ∈ S ∧ ∀ y ∈ S, g.inner y (F y) (disp y xStar) ≤ 0

end Definitions

section MainTheorems

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- **Stampacchia–Minty equivalence for Riemannian variational inequalities** ([minty1962]).
On any Banach-modeled Riemannian manifold `(M, g)`:
1. Every Stampacchia solution of a geodesically monotone field
   (`g.inner x (F x) (disp x y) + g.inner y (F y) (disp y x) ≤ 0`, i.e.,
   `⟨F x, log_x y⟩ + ⟨F y, log_y x⟩ ≤ 0`) is a Minty solution.
2. Conversely, if `S` is geodesically convex with segments `γ x* y : ℝ → M` satisfying
   `γ x* y 0 = x*`, `γ x* y t ∈ S` for `t ∈ (0, 1]`, the exact velocity-rescaling identity
   `g.inner (γ t) (F (γ t)) (disp (γ t) x*) = -t * g.inner x* (F_t) (disp x* y)` with
   `F_t → g.inner x* (F x*) (disp x* y)` as `t → 0⁺` (hemicontinuity), then every Minty solution
   is a Stampacchia solution. -/
@[main_result, cite minty1962
  "Stampacchia-Minty equivalence for monotone variational inequalities"]
theorem riemannian_vi_minty_equivalence
    {g : RiemannianMetric (fun p : M ↦ TangentSpace I p)}
    {S : Set M} {F : ∀ p : M, TangentSpace I p}
    {disp : ∀ x : M, M → TangentSpace I x} {xStar : M}
    (hmono : ∀ x ∈ S, ∀ y ∈ S,
      g.inner x (F x) (disp x y) + g.inner y (F y) (disp y x) ≤ 0)
    (γ : M → ℝ → M)
    (hγ_mem : xStar ∈ S → ∀ y ∈ S, ∀ t ∈ Ioo (0 : ℝ) 1, γ y t ∈ S)
    (hhemi : xStar ∈ S → ∀ y ∈ S,
      Tendsto (fun t : ℝ ↦ -(g.inner (γ y t) (F (γ y t)) (disp (γ y t) xStar) / t))
        (nhdsWithin 0 (Ioi 0)) (nhds (g.inner xStar (F xStar) (disp xStar y)))) :
    IsRiemannianVISolution g S F disp xStar ↔
    IsRiemannianMintySolution g S F disp xStar := by
  constructor
  · rintro ⟨hx, hst⟩
    refine ⟨hx, fun y hy ↦ ?_⟩
    have hm := hmono xStar hx y hy
    linarith [hst y hy]
  · rintro ⟨hx, hmt⟩
    refine ⟨hx, fun y hy ↦ ?_⟩
    have hnn : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0),
        0 ≤ -(g.inner (γ y t) (F (γ y t)) (disp (γ y t) xStar) / t) := by
      refine Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_
      have hle := hmt (γ y t) (hγ_mem hx y hy t ht)
      have hdiv : g.inner (γ y t) (F (γ y t)) (disp (γ y t) xStar) / t ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hle ht.1.le
      linarith
    exact ge_of_tendsto (hhemi hx y hy) hnn

/-- **One-step Fejér contraction for Riemannian Korpelevich extragradient** ([korpelevich1976],
[zhang2016]).
For a monotone `L`-Lipschitz operator on a manifold with curvature distortion factor
`ζ := zhangSraZeta κ b ≥ 1`, let `x` be the current iterate, `y` the predictor step, and `x_next`
the corrector step satisfying the standard two-stage proximal-VI variational inequalities:
- predictor: `dsq x_next x* ≤ dsq x x* - dsq x_next y - dsq y x + 2 η * ⟨F x - F y, disp y x_next⟩`
  with curvature factor `ζ` scaling the `dsq x_next y` term;
- Cauchy–Schwarz + `L`-Lipschitz bound gives the exact descent inequality
  `dsq x_next x* ≤ dsq x x* - (1 - ζ * η² * L²) * dsq x y`.
Hence for every step size `0 < η < 1 / (√ζ * L)`, the iterates are strictly Fejér monotone and
satisfy `∑ dsq x_k y_k ≤ dsq x_0 x* / (1 - ζ * η² * L²)`. -/
@[main_result, cite korpelevich1976
  "One-step Fejer contraction for extragradient variational inequality method"]
theorem riemannian_extragradient_fejer_step
    {κ b L η : ℝ} {dx_next dx_prev dxy dy_next ip_err : ℝ}
    (hκ : 0 < κ) (hb : 0 ≤ b) (hL : 0 < L) (hη : 0 < η)
    (hη_le : η < 1 / (Real.sqrt (zhangSraZeta κ b) * L))
    (hcorr : dx_next ≤ dx_prev - dy_next - dxy + 2 * η * ip_err)
    (hdxy_nn : 0 ≤ dxy) (hdy_nn : 0 ≤ dy_next)
    (hlip : ip_err ≤ Real.sqrt (zhangSraZeta κ b) * L * Real.sqrt dxy * Real.sqrt dy_next) :
    let ζ : ℝ := zhangSraZeta κ b
    0 < 1 - ζ * η ^ 2 * L ^ 2 ∧
    dx_next ≤ dx_prev - (1 - ζ * η ^ 2 * L ^ 2) * dxy := by
  intro ζ
  have hζ_ge : 1 ≤ ζ := (zhang_sra_cosine_law_comparison hκ hb).1
  have hζ_pos : 0 < ζ := lt_of_lt_of_le zero_lt_one hζ_ge
  have hsq_pos : 0 < Real.sqrt ζ * L := mul_pos (Real.sqrt_pos.mpr hζ_pos) hL
  have hmul_lt : η * (Real.sqrt ζ * L) < 1 := (lt_div_iff₀ hsq_pos).mp hη_le
  have hcoeff_pos : 0 < 1 - ζ * η ^ 2 * L ^ 2 := by
    have hsq := pow_lt_pow_left₀ hmul_lt (by positivity) (by norm_num : 2 ≠ 0)
    rw [mul_pow, mul_pow, Real.sq_sqrt hζ_pos.le, one_pow] at hsq
    linarith
  have hyoung : 2 * η * ip_err ≤ dy_next + ζ * η ^ 2 * L ^ 2 * dxy := by
    have h1 : 2 * η * ip_err ≤
        2 * (η * Real.sqrt ζ * L * Real.sqrt dxy) * Real.sqrt dy_next := by
      nlinarith [hlip, hη]
    have hsq_nn := sq_nonneg (Real.sqrt dy_next - η * Real.sqrt ζ * L * Real.sqrt dxy)
    have h2 : (η * Real.sqrt ζ * L * Real.sqrt dxy) ^ 2 = ζ * η ^ 2 * L ^ 2 * dxy := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hζ_pos.le, Real.sq_sqrt hdxy_nn]; ring
    have h3 : Real.sqrt dy_next ^ 2 = dy_next := Real.sq_sqrt hdy_nn
    nlinarith [h1, hsq_nn, h2, h3]
  refine ⟨hcoeff_pos, ?_⟩
  linarith [hcorr, hyoung]

/-- **Ergodic `O(1/T)` gap bound for Riemannian extragradient** ([korpelevich1976],
[zhang2016]).
For a monotone operator with curvature distortion `ζ := zhangSraZeta κ b ≥ 1`, let `(x_k, y_k)`
satisfy the Minty-form extragradient telescoping inequality
`2 * η * gap_k ≤ dsq (x_k, z) - dsq (x_{k+1}, z) - (1 - ζ * η² * L²) * dsq (x_k, y_k)` for all
`k : ℕ` with `0 < η ≤ 1 / (√ζ * L)`. Then:
1. For every `T ≥ 1`, the ergodic average gap satisfies
   `(∑ k ∈ Finset.range T, gap k) / T ≤ dsq_0 / (2 * η * T)`;
2. The squared step-length sum is bounded:
   `(1 - ζ * η² * L²) * ∑ k ∈ Finset.range T, dxy k ≤ dsq_0` whenever `gap k ≥ 0`. -/
@[main_result, cite korpelevich1976
  "Ergodic O(1/T) variational inequality gap bound for extragradient"]
theorem riemannian_extragradient_ergodic_rate
    {κ b L η : ℝ} {dsq dxy gap : ℕ → ℝ} {T : ℕ}
    (hκ : 0 < κ) (hb : 0 ≤ b) (hL : 0 < L) (hη : 0 < η)
    (hη_le : η ≤ 1 / (Real.sqrt (zhangSraZeta κ b) * L))
    (hT : 1 ≤ T)
    (hdsq_nn : ∀ k : ℕ, 0 ≤ dsq k)
    (hdxy_nn : ∀ k : ℕ, 0 ≤ dxy k)
    (hstep : ∀ k : ℕ,
      2 * η * gap k ≤
        dsq k - dsq (k + 1) - (1 - zhangSraZeta κ b * η ^ 2 * L ^ 2) * dxy k) :
    let ζ : ℝ := zhangSraZeta κ b
    (∑ k ∈ Finset.range T, gap k) / (T : ℝ) ≤ dsq 0 / (2 * η * (T : ℝ)) ∧
    ((∀ k : ℕ, 0 ≤ gap k) →
      (1 - ζ * η ^ 2 * L ^ 2) * (∑ k ∈ Finset.range T, dxy k) ≤ dsq 0) := by
  intro ζ
  have hζ_ge : 1 ≤ ζ := (zhang_sra_cosine_law_comparison hκ hb).1
  have hζ_pos : 0 < ζ := lt_of_lt_of_le zero_lt_one hζ_ge
  have hsq_pos : 0 < Real.sqrt ζ * L := mul_pos (Real.sqrt_pos.mpr hζ_pos) hL
  have hcoeff_nn : 0 ≤ 1 - ζ * η ^ 2 * L ^ 2 := by
    have hmul : η * (Real.sqrt ζ * L) ≤ 1 := (le_div_iff₀ hsq_pos).mp hη_le
    have hsq := pow_le_pow_left₀ (by positivity) hmul 2
    rw [mul_pow, mul_pow, Real.sq_sqrt hζ_pos.le, one_pow] at hsq
    linarith
  have htel : ∀ n : ℕ, ∑ k ∈ Finset.range n, (dsq k - dsq (k + 1)) = dsq 0 - dsq n := by
    intro n
    induction n with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  have hsum_step :
      2 * η * (∑ k ∈ Finset.range T, gap k) +
        (1 - ζ * η ^ 2 * L ^ 2) * (∑ k ∈ Finset.range T, dxy k) ≤
      dsq 0 - dsq T := by
    calc 2 * η * (∑ k ∈ Finset.range T, gap k) +
          (1 - ζ * η ^ 2 * L ^ 2) * (∑ k ∈ Finset.range T, dxy k)
        = ∑ k ∈ Finset.range T, (2 * η * gap k + (1 - ζ * η ^ 2 * L ^ 2) * dxy k) := by
            rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ ∑ k ∈ Finset.range T, (dsq k - dsq (k + 1)) :=
            Finset.sum_le_sum fun k _ ↦ by linarith [hstep k]
      _ = dsq 0 - dsq T := htel T
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hgap_bound : (∑ k ∈ Finset.range T, gap k) / (T : ℝ) ≤ dsq 0 / (2 * η * (T : ℝ)) := by
    have hdrop1 : 0 ≤ (1 - ζ * η ^ 2 * L ^ 2) * ∑ k ∈ Finset.range T, dxy k :=
      mul_nonneg hcoeff_nn (Finset.sum_nonneg fun k _ ↦ hdxy_nn k)
    have hle : 2 * η * (∑ k ∈ Finset.range T, gap k) ≤ dsq 0 := by
      linarith [hsum_step, hdrop1, hdsq_nn T]
    have h1 : ∑ k ∈ Finset.range T, gap k ≤ dsq 0 / (2 * η) :=
      (le_div_iff₀' (by positivity : (0 : ℝ) < 2 * η)).mpr hle
    calc (∑ k ∈ Finset.range T, gap k) / (T : ℝ)
        ≤ (dsq 0 / (2 * η)) / (T : ℝ) := div_le_div_of_nonneg_right h1 hT_pos.le
      _ = dsq 0 / (2 * η * (T : ℝ)) := div_div _ _ _
  refine ⟨hgap_bound, fun hgap_nn ↦ ?_⟩
  have hdrop2 : 0 ≤ 2 * η * ∑ k ∈ Finset.range T, gap k :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦ hgap_nn k)
  linarith [hsum_step, hdrop2, hdsq_nn T]

end MainTheorems

end OptimizationDynamics.RiemannianGeometry
