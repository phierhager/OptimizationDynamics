/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convolution
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import OptimizationDynamics.Meta.Provenance

/-! # Box Spectral & Geometric Rellich–Kondrachov Compactness

Formalizes BOTH:

**Part A — Spectral Rellich–Kondrachov compactness on `d`-D coordinate boxes** (`BoxL2 d`,
exact Dirichlet/Neumann eigenvalues, finite-rank truncations, sharp Poincaré–Friedrichs, compact
resolvent).

**Part B — Geometric Fréchet–Kolmogorov & Rellich–Kondrachov (`W^{1,p}(Ω) ↪↪ L^q(Ω)`)**
on arbitrary bounded measurable sets `Ω ⊆ ℝ^d` for ALL `d ≥ 1` and ALL `1 ≤ p < ∞`:
- `frechet_kolmogorov_compact_lp`: sequential compactness in `L^p(ℝ^d)` for any bounded-support,
  `L^p`-bounded, `L^p`-equitranslational sequence (via smooth bump mollification +
  `BoundedContinuousFunction.arzela_ascoli₂` + Cantor diagonalization + completeness of `L^p`).
- `eLpNorm_sub_translate_le_weak`: uniform `L^p` translation modulus
  `eLpNorm (fun x ↦ u (x + h) - u x) p volume ≤ ‖h‖ * ∑ i, eLpNorm (g i) p volume` for weak
  `W^{1,p}(ℝ^d)` functions.
- `rellich_kondrachov_w1p_lp`: **geometric `W^{1,p}_0(Ω) ↪↪ L^p(Ω)`** compact embedding
  (arbitrary bounded measurable `Ω ⊆ ℝ^d`, all `d ≥ 1`, all `1 ≤ p < ∞`).
- `rellich_kondrachov_w1p_lq_of_lpstar`: **subcritical `L^q` (`1 ≤ q < p*`)** compact embedding
  via Hölder interpolation between `L^p` and `L^{p*}` (and `L^1..L^p` on finite-measure `Ω`).

## References

* [evans2010]
* [brezis2011]
-/

@[expose] public section

set_option linter.style.longFile 1700

noncomputable section

open Set Filter Topology Finset MeasureTheory
open scoped ENNReal BigOperators BoundedContinuousFunction Convolution

namespace OptimizationDynamics.PDE.Elliptic.RellichKondrachovBox

section SpectralDiagonalCompactness

/-- Real `ℓ²(ℕ^d)` coefficient space for non-periodic cosine/sine expansions on a `d`-D box. -/
abbrev BoxL2 (d : ℕ) := lp (fun _ : Fin d → ℕ ↦ ℝ) 2

/-- Finite multi-index box `{ k : Fin d → ℕ | ∀ i, k i ≤ N }`. -/
def modeBox (d N : ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.range (N + 1)

lemma mem_modeBox_iff {d N : ℕ} {k : Fin d → ℕ} :
    k ∈ modeBox d N ↔ ∀ i : Fin d, k i ≤ N := by
  simp [modeBox]

/-- Bounded diagonal multiplier operator `u_k ↦ w_k * u_k` on `BoxL2 d`. -/
def diagMulL2 {d : ℕ} (w : (Fin d → ℕ) → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ k : Fin d → ℕ, |w k| ≤ B) : BoxL2 d →L[ℝ] BoxL2 d :=
  have hmem : ∀ u : BoxL2 d, Memℓp (fun k ↦ w k * u k) 2 := fun u ↦ by
    rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
    have hu := (lp.memℓp u).summable (by norm_num : 0 < (2 : ENNReal).toReal)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] at hu ⊢
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) (hu.mul_left (B ^ 2))
    rw [mul_pow]
    have hw2 : w k ^ 2 ≤ B ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg (w k)) (hw k) 2
      simpa only [sq_abs] using this
    exact mul_le_mul_of_nonneg_right hw2 (sq_nonneg (u k))
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun k ↦ w k * u k, hmem u⟩
      map_add' := fun u v ↦ by ext k; exact mul_add (w k) (u k) (v k)
      map_smul' := fun r u ↦ by ext k; change w k * (r * u k) = r * (w k * u k); ring }
    B
    (fun u ↦ by
      let v : BoxL2 d := ⟨fun k ↦ w k * u k, hmem u⟩
      change ‖v‖ ≤ B * ‖u‖
      have hv2 : ‖v‖ ^ 2 = ∑' k : Fin d → ℕ, (w k * u k) ^ 2 := by
        have := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) v
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using this
      have hu2 : ‖u‖ ^ 2 = ∑' k : Fin d → ℕ, u k ^ 2 := by
        have := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) u
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using this
      have hus : Summable (fun k : Fin d → ℕ ↦ u k ^ 2) := by
        have := (lp.memℓp u).summable (by norm_num : 0 < (2 : ENNReal).toReal)
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using this
      have hvs : Summable (fun k : Fin d → ℕ ↦ (w k * u k) ^ 2) := by
        have := (hmem u).summable (by norm_num : 0 < (2 : ENNReal).toReal)
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using this
      have hsq : ‖v‖ ^ 2 ≤ (B * ‖u‖) ^ 2 := by
        rw [hv2, mul_pow, hu2, ← tsum_mul_left]
        refine hvs.tsum_le_tsum (fun k ↦ ?_) (hus.mul_left (B ^ 2))
        rw [mul_pow]
        have hw2 : w k ^ 2 ≤ B ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg (w k)) (hw k) 2
          simpa only [sq_abs] using this
        exact mul_le_mul_of_nonneg_right hw2 (sq_nonneg (u k))
      exact (sq_le_sq₀ (norm_nonneg v) (mul_nonneg hB (norm_nonneg u))).mp hsq)

/-- Finite-rank truncation of `diagMulL2 w` to the finite box `modeBox d N`. -/
def diagTruncL2 {d : ℕ} (w : (Fin d → ℕ) → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ k : Fin d → ℕ, |w k| ≤ B) (N : ℕ) : BoxL2 d →L[ℝ] BoxL2 d :=
  diagMulL2 (fun k ↦ if k ∈ modeBox d N then w k else 0) hB fun k ↦ by
    split_ifs
    · exact hw k
    · simpa only [abs_zero] using hB

/-- Every finite-rank diagonal truncation `diagTruncL2 w hB hw N` is a compact operator. -/
lemma isCompactOperator_diagTruncL2 {d : ℕ} (w : (Fin d → ℕ) → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hw : ∀ k : Fin d → ℕ, |w k| ≤ B) (N : ℕ) :
    IsCompactOperator (diagTruncL2 w hB hw N) := by
  let S := modeBox d N
  let P : BoxL2 d →L[ℝ] (S → ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun u k ↦ w k.1 * u k.1
        map_add' := fun u v ↦ by ext k; exact mul_add _ _ _
        map_smul' := fun r u ↦ by ext k; change w k.1 * (r * u k.1) = r * (w k.1 * u k.1); ring }
      B
      (fun u ↦ by
        rw [pi_norm_le_iff_of_nonneg (mul_nonneg hB (norm_nonneg u))]
        intro k
        calc ‖w k.1 * u k.1‖ = |w k.1| * ‖u k.1‖ := by rw [norm_mul, Real.norm_eq_abs]
          _ ≤ B * ‖u‖ := mul_le_mul (hw k.1)
              (lp.norm_apply_le_norm (by norm_num) u k.1) (norm_nonneg _) hB)
  let mkVec (c : S → ℝ) : BoxL2 d :=
    ⟨fun k ↦ if hk : k ∈ S then c ⟨k, hk⟩ else 0, by
      change Memℓp (fun k ↦ if hk : k ∈ S then c ⟨k, hk⟩ else 0) 2
      rw [memℓp_gen_iff (by norm_num : 0 < (2 : ENNReal).toReal)]
      refine summable_of_ne_finset_zero (s := S) fun k hk ↦ ?_
      simp [hk]⟩
  let I : (S → ℝ) →L[ℝ] BoxL2 d :=
    LinearMap.mkContinuous
      { toFun := mkVec
        map_add' := fun c₁ c₂ ↦ by
          ext k
          change (if hk : k ∈ S then (c₁ + c₂) ⟨k, hk⟩ else 0) =
            (if hk : k ∈ S then c₁ ⟨k, hk⟩ else 0) + (if hk : k ∈ S then c₂ ⟨k, hk⟩ else 0)
          by_cases hk : k ∈ S <;> simp [hk]
        map_smul' := fun r c ↦ by
          ext k
          change (if hk : k ∈ S then (r • c) ⟨k, hk⟩ else 0) =
            r * (if hk : k ∈ S then c ⟨k, hk⟩ else 0)
          by_cases hk : k ∈ S <;> simp [hk] }
      (Real.sqrt S.card)
      (fun c ↦ by
        let v : BoxL2 d := mkVec c
        change ‖v‖ ≤ Real.sqrt S.card * ‖c‖
        have hv2 : ‖v‖ ^ 2 = ∑' k : Fin d → ℕ, (v k) ^ 2 := by
          have := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) v
          simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using this
        have hfin : ∑' k : Fin d → ℕ, (v k) ^ 2 = ∑ k ∈ S, (v k) ^ 2 :=
          tsum_eq_sum fun k hk ↦ by simp [v, mkVec, hk]
        have hle : ∑ k ∈ S, (v k) ^ 2 ≤ S.card * ‖c‖ ^ 2 := by
          calc ∑ k ∈ S, (v k) ^ 2
              ≤ ∑ _k ∈ S, ‖c‖ ^ 2 := Finset.sum_le_sum fun k hk ↦ by
                have hck : ‖c ⟨k, hk⟩‖ ≤ ‖c‖ := norm_le_pi_norm c ⟨k, hk⟩
                have hvk : v k = c ⟨k, hk⟩ := by simp [v, mkVec, hk]
                rw [hvk]
                have := pow_le_pow_left₀ (norm_nonneg _) hck 2
                simpa only [Real.norm_eq_abs, sq_abs] using this
            _ = S.card * ‖c‖ ^ 2 := by simp
        have hsq : ‖v‖ ^ 2 ≤ (Real.sqrt S.card * ‖c‖) ^ 2 := by
          rw [hv2, hfin, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
          exact hle
        exact (sq_le_sq₀ (norm_nonneg v) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg c))).mp hsq)
  have hfact : (diagTruncL2 w hB hw N : BoxL2 d → BoxL2 d) = fun u ↦ I (P u) := by
    funext u
    ext k
    by_cases hk : k ∈ S
    · change (if k ∈ S then w k else 0) * u k = (mkVec (P u)) k
      simp [mkVec, P, hk]
    · change (if k ∈ S then w k else 0) * u k = (mkVec (P u)) k
      simp [mkVec, hk]
  have hP_cpt : IsCompactOperator (P : BoxL2 d → (S → ℝ)) :=
    (isCompactOperator_iff_isCompact_closure_image_closedBall P.toLinearMap zero_lt_one).mpr
      ((isCompact_closedBall (0 : S → ℝ) ‖P‖).of_isClosed_subset isClosed_closure
        (closure_minimal (fun _ ⟨u, hu, hEq⟩ ↦ by
          rw [← hEq, mem_closedBall_zero_iff]
          have hur : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.mp hu
          calc ‖P.toLinearMap u‖ = ‖P u‖ := rfl
            _ ≤ ‖P‖ * ‖u‖ := P.le_opNorm u
            _ ≤ ‖P‖ * 1 := mul_le_mul_of_nonneg_left hur (norm_nonneg P)
            _ = ‖P‖ := mul_one _)
          Metric.isClosed_closedBall))
  rw [hfact]
  exact hP_cpt.clm_comp I

/-- **Unconditional diagonal compactness criterion on `ℓ²(ℕ^d)`**:
if `|w k| ≤ ε N` whenever `k ∉ modeBox d N` and `ε N → 0`, then `diagMulL2 w` is compact!
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Theorem 6.6" (relation := adapted)]
theorem isCompactOperator_diagMulL2_of_tendsto {d : ℕ} (w : (Fin d → ℕ) → ℝ)
    {B : ℝ} (hB : 0 ≤ B) (hw : ∀ k : Fin d → ℕ, |w k| ≤ B)
    (ε : ℕ → ℝ) (hε_nn : ∀ N, 0 ≤ ε N) (hε_tend : Tendsto ε atTop (𝓝 0))
    (htail : ∀ (N : ℕ) (k : Fin d → ℕ), k ∉ modeBox d N → |w k| ≤ ε N) :
    IsCompactOperator (diagMulL2 w hB hw) := by
  refine isCompactOperator_of_tendsto (l := atTop) (F := diagTruncL2 w hB hw) ?_
    (Eventually.of_forall fun N ↦ isCompactOperator_diagTruncL2 w hB hw N)
  rw [Metric.tendsto_atTop]
  intro δ hδ
  rw [Metric.tendsto_atTop] at hε_tend
  obtain ⟨N₀, hN₀⟩ := hε_tend δ hδ
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [dist_eq_norm]
  have hdiff_le : ‖diagTruncL2 w hB hw N - diagMulL2 w hB hw‖ ≤ ε N := by
    refine ContinuousLinearMap.opNorm_le_bound _ (hε_nn N) fun u ↦ ?_
    let v : BoxL2 d := (diagTruncL2 w hB hw N - diagMulL2 w hB hw) u
    change ‖v‖ ≤ ε N * ‖u‖
    have hv_eq : ∀ k : Fin d → ℕ, v k = if k ∈ modeBox d N then 0 else -(w k * u k) := fun k ↦ by
      change (if k ∈ modeBox d N then w k else 0) * u k - w k * u k = _
      split_ifs <;> ring
    have hv2 : ‖v‖ ^ 2 = ∑' k : Fin d → ℕ, (v k) ^ 2 := by
      have := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) v
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using this
    have hu2 : ‖u‖ ^ 2 = ∑' k : Fin d → ℕ, u k ^ 2 := by
      have := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) u
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using this
    have hus : Summable (fun k : Fin d → ℕ ↦ u k ^ 2) := by
      have := (lp.memℓp u).summable (by norm_num : 0 < (2 : ENNReal).toReal)
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using this
    have hvs : Summable (fun k : Fin d → ℕ ↦ (v k) ^ 2) := by
      have := (lp.memℓp v).summable (by norm_num : 0 < (2 : ENNReal).toReal)
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using this
    have hsq : ‖v‖ ^ 2 ≤ (ε N * ‖u‖) ^ 2 := by
      rw [hv2, mul_pow, hu2, ← tsum_mul_left]
      refine hvs.tsum_le_tsum (fun k ↦ ?_) (hus.mul_left (ε N ^ 2))
      rw [hv_eq k]
      by_cases hk : k ∈ modeBox d N
      · simp only [hk, ↓reduceIte, zero_pow two_ne_zero]; positivity
      · simp only [hk, ↓reduceIte, neg_sq, mul_pow]
        have hw2 : w k ^ 2 ≤ ε N ^ 2 := by
          have := pow_le_pow_left₀ (abs_nonneg (w k)) (htail N k hk) 2
          simpa only [sq_abs] using this
        exact mul_le_mul_of_nonneg_right hw2 (sq_nonneg (u k))
    exact (sq_le_sq₀ (norm_nonneg v) (mul_nonneg (hε_nn N) (norm_nonneg u))).mp hsq
  have hlt : ε N < δ := by
    have := hN₀ N hN
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hε_nn N)] at this
  exact hdiff_le.trans_lt hlt

end SpectralDiagonalCompactness

section BoxRellichKondrachov

/-- Dirichlet Laplacian eigenvalue `λ_k^D = π² ∑_i ((k_i + 1) / L_i)²` on `Π_i [0, L_i]`. -/
def boxDirichletEig {d : ℕ} (L : Fin d → ℝ) (k : Fin d → ℕ) : ℝ :=
  Real.pi ^ 2 * ∑ i : Fin d, (((k i + 1 : ℕ) : ℝ) / L i) ^ 2

/-- Neumann Laplacian eigenvalue `λ_k^N = π² ∑_i (k_i / L_i)²` on `Π_i [0, L_i]`. -/
def boxNeumannEig {d : ℕ} (L : Fin d → ℝ) (k : Fin d → ℕ) : ℝ :=
  Real.pi ^ 2 * ∑ i : Fin d, ((k i : ℝ) / L i) ^ 2

lemma boxDirichletEig_nonneg {d : ℕ} (L : Fin d → ℝ) (k : Fin d → ℕ) :
    0 ≤ boxDirichletEig L k :=
  mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

lemma boxNeumannEig_nonneg {d : ℕ} (L : Fin d → ℝ) (k : Fin d → ℕ) :
    0 ≤ boxNeumannEig L k :=
  mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

lemma boxNeumannEig_le_dirichletEig {d : ℕ} {L : Fin d → ℝ} (hL : ∀ i, 0 < L i)
    (k : Fin d → ℕ) : boxNeumannEig L k ≤ boxDirichletEig L k := by
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (sq_nonneg _)
  have h1 : (k i : ℝ) / L i ≤ ((k i + 1 : ℕ) : ℝ) / L i :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ (k i)) (hL i).le
  exact pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) (hL i).le) h1 2

/-- Exact first Dirichlet eigenvalue lower bound: `λ₁(Q) = boxDirichletEig L 0 ≤ λ_k^D`. -/
lemma boxDirichletEig_zero_le {d : ℕ} {L : Fin d → ℝ} (hL : ∀ i, 0 < L i)
    (k : Fin d → ℕ) : boxDirichletEig L 0 ≤ boxDirichletEig L k := by
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (sq_nonneg _)
  have h1 : ((0 + 1 : ℕ) : ℝ) / L i ≤ ((k i + 1 : ℕ) : ℝ) / L i :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le (k i))) (hL i).le
  exact pow_le_pow_left₀ (div_nonneg (by positivity) (hL i).le) h1 2

/-- Tail lower bound for Neumann eigenvalues outside `modeBox d N`. -/
lemma boxNeumannEig_tail_ge {d : ℕ} {L : Fin d → ℝ} {M : ℝ}
    (hL : ∀ i, 0 < L i) (hM : ∀ i, L i ≤ M) (hM_pos : 0 < M)
    {N : ℕ} {k : Fin d → ℕ} (hk : k ∉ modeBox d N) :
    Real.pi ^ 2 * (((N + 1 : ℕ) : ℝ) / M) ^ 2 ≤ boxNeumannEig L k := by
  rw [mem_modeBox_iff] at hk; push Not at hk
  obtain ⟨i₀, hi₀⟩ := hk
  have hsingle : (((N + 1 : ℕ) : ℝ) / M) ^ 2 ≤ ((k i₀ : ℝ) / L i₀) ^ 2 := by
    have h1 : ((N + 1 : ℕ) : ℝ) / M ≤ (k i₀ : ℝ) / M :=
      div_le_div_of_nonneg_right (by exact_mod_cast hi₀) hM_pos.le
    have h2 : (k i₀ : ℝ) / M ≤ (k i₀ : ℝ) / L i₀ :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (hL i₀) (hM i₀)
    exact pow_le_pow_left₀ (div_nonneg (by positivity) hM_pos.le) (h1.trans h2) 2
  have hsum : ((k i₀ : ℝ) / L i₀) ^ 2 ≤ ∑ i : Fin d, ((k i : ℝ) / L i) ^ 2 :=
    Finset.single_le_sum (fun i _ ↦ sq_nonneg ((k i : ℝ) / L i)) (Finset.mem_univ i₀)
  exact mul_le_mul_of_nonneg_left (hsingle.trans hsum) (sq_nonneg _)

/-- **Unconditional `d`-D Rellich–Kondrachov compactness (Neumann `H¹(Q) ↪↪ L²(Q)`)**
on ANY box `Q = Π_i [0, L_i]` (`L_i > 0`, ALL `d : ℕ`)!
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 5.7" (relation := adapted)]
theorem rellich_kondrachov_neumann_box {d : ℕ} (L : Fin d → ℝ) (hL : ∀ i, 0 < L i) :
    IsCompactOperator (diagMulL2 (fun k ↦ (Real.sqrt (1 + boxNeumannEig L k))⁻¹)
      zero_le_one fun k ↦ by
        rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        have h1 : (1 : ℝ) ≤ Real.sqrt (1 + boxNeumannEig L k) :=
          Real.one_le_sqrt.mpr (by linarith [boxNeumannEig_nonneg L k])
        exact inv_le_one_of_one_le₀ h1) := by
  let M : ℝ := 1 + ∑ i : Fin d, L i
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ i : Fin d, L i := Finset.sum_nonneg fun i _ ↦ (hL i).le
    linarith
  have hM : ∀ i : Fin d, L i ≤ M := fun i ↦ by
    have := Finset.single_le_sum (fun j _ ↦ (hL j).le) (Finset.mem_univ i)
    linarith
  let ε : ℕ → ℝ := fun N ↦ (Real.sqrt (1 + Real.pi ^ 2 * (((N + 1 : ℕ) : ℝ) / M) ^ 2))⁻¹
  refine isCompactOperator_diagMulL2_of_tendsto _ zero_le_one _ ε
    (fun _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)) ?_ fun N k hk ↦ ?_
  · rw [Metric.tendsto_atTop]
    intro δ hδ
    let K : ℕ := Nat.ceil (M / (Real.pi * δ))
    refine ⟨K, fun N hN ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    have hge : M / (Real.pi * δ) ≤ ((N + 1 : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (hN.trans (Nat.le_succ N)))
    have h1 : (δ⁻¹ : ℝ) ^ 2 < 1 + Real.pi ^ 2 * (((N + 1 : ℕ) : ℝ) / M) ^ 2 := by
      have hle : δ⁻¹ ≤ Real.pi * (((N + 1 : ℕ) : ℝ) / M) := by
        have hm := mul_le_mul_of_nonneg_left hge (div_pos Real.pi_pos hM_pos).le
        have heq : (Real.pi / M) * (M / (Real.pi * δ)) = δ⁻¹ := by
          field_simp [hM_pos.ne', Real.pi_ne_zero, hδ.ne']
        rw [heq] at hm
        linarith [show (Real.pi / M) * ((N + 1 : ℕ) : ℝ) = Real.pi * (((N + 1 : ℕ) : ℝ) / M) by
          ring]
      have hsq : (δ⁻¹ : ℝ) ^ 2 ≤ Real.pi ^ 2 * (((N + 1 : ℕ) : ℝ) / M) ^ 2 := by
        have := pow_le_pow_left₀ (inv_nonneg.mpr hδ.le) hle 2
        linarith [show (Real.pi * (((N + 1 : ℕ) : ℝ) / M)) ^ 2 =
          Real.pi ^ 2 * (((N + 1 : ℕ) : ℝ) / M) ^ 2 by ring]
      linarith
    have hsq_lt : δ⁻¹ < Real.sqrt (1 + Real.pi ^ 2 * (((N + 1 : ℕ) : ℝ) / M) ^ 2) := by
      rw [← Real.sqrt_sq (inv_nonneg.mpr hδ.le)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) h1
    simpa only [inv_inv] using inv_strictAnti₀ (inv_pos.mpr hδ) hsq_lt
  · rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    refine inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) ?_
    refine Real.sqrt_le_sqrt ?_
    linarith [boxNeumannEig_tail_ge hL hM hM_pos hk]

/-- **Unconditional `d`-D Rellich–Kondrachov compactness (Dirichlet `H¹₀(Q) ↪↪ L²(Q)`)**
on ANY box `Q = Π_i [0, L_i]` (`L_i > 0`, ALL `d : ℕ`)!
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 5.7" (relation := adapted)]
theorem rellich_kondrachov_dirichlet_box {d : ℕ} (L : Fin d → ℝ) (hL : ∀ i, 0 < L i) :
    IsCompactOperator (diagMulL2 (fun k ↦ (Real.sqrt (1 + boxDirichletEig L k))⁻¹)
      zero_le_one fun k ↦ by
        rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
        have h1 : (1 : ℝ) ≤ Real.sqrt (1 + boxDirichletEig L k) :=
          Real.one_le_sqrt.mpr (by linarith [boxDirichletEig_nonneg L k])
        exact inv_le_one_of_one_le₀ h1) := by
  let M : ℝ := 1 + ∑ i : Fin d, L i
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ i : Fin d, L i := Finset.sum_nonneg fun i _ ↦ (hL i).le
    linarith
  have hM : ∀ i : Fin d, L i ≤ M := fun i ↦ by
    have := Finset.single_le_sum (fun j _ ↦ (hL j).le) (Finset.mem_univ i)
    linarith
  let ε : ℕ → ℝ := fun N ↦ (Real.sqrt (1 + Real.pi ^ 2 * (((N + 1 : ℕ) : ℝ) / M) ^ 2))⁻¹
  refine isCompactOperator_diagMulL2_of_tendsto _ zero_le_one _ ε
    (fun _ ↦ inv_nonneg.mpr (Real.sqrt_nonneg _)) ?_ fun N k hk ↦ ?_
  · rw [Metric.tendsto_atTop]
    intro δ hδ
    let K : ℕ := Nat.ceil (M / (Real.pi * δ))
    refine ⟨K, fun N hN ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    have hge : M / (Real.pi * δ) ≤ ((N + 1 : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (hN.trans (Nat.le_succ N)))
    have h1 : (δ⁻¹ : ℝ) ^ 2 < 1 + Real.pi ^ 2 * (((N + 1 : ℕ) : ℝ) / M) ^ 2 := by
      have hle : δ⁻¹ ≤ Real.pi * (((N + 1 : ℕ) : ℝ) / M) := by
        have hm := mul_le_mul_of_nonneg_left hge (div_pos Real.pi_pos hM_pos).le
        have heq : (Real.pi / M) * (M / (Real.pi * δ)) = δ⁻¹ := by
          field_simp [hM_pos.ne', Real.pi_ne_zero, hδ.ne']
        rw [heq] at hm
        linarith [show (Real.pi / M) * ((N + 1 : ℕ) : ℝ) = Real.pi * (((N + 1 : ℕ) : ℝ) / M) by
          ring]
      have hsq : (δ⁻¹ : ℝ) ^ 2 ≤ Real.pi ^ 2 * (((N + 1 : ℕ) : ℝ) / M) ^ 2 := by
        have := pow_le_pow_left₀ (inv_nonneg.mpr hδ.le) hle 2
        linarith [show (Real.pi * (((N + 1 : ℕ) : ℝ) / M)) ^ 2 =
          Real.pi ^ 2 * (((N + 1 : ℕ) : ℝ) / M) ^ 2 by ring]
      linarith
    have hsq_lt : δ⁻¹ < Real.sqrt (1 + Real.pi ^ 2 * (((N + 1 : ℕ) : ℝ) / M) ^ 2) := by
      rw [← Real.sqrt_sq (inv_nonneg.mpr hδ.le)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) h1
    simpa only [inv_inv] using inv_strictAnti₀ (inv_pos.mpr hδ) hsq_lt
  · rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    refine inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) ?_
    refine Real.sqrt_le_sqrt ?_
    linarith [boxNeumannEig_tail_ge hL hM hM_pos hk, boxNeumannEig_le_dirichletEig hL k]

/-- **Unconditional compact resolvent of `(-Δ + c₀)`** on `L²(Q)` with Dirichlet BCs
(ALL `d : ℕ`, ALL `c₀ > 0`, ALL `L_i > 0`)!
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Theorem 9.26" (relation := adapted)]
theorem compact_resolvent_dirichlet_box {d : ℕ} (L : Fin d → ℝ) (hL : ∀ i, 0 < L i)
    {c₀ : ℝ} (hc₀ : 0 < c₀) :
    IsCompactOperator (diagMulL2 (fun k ↦ (c₀ + boxDirichletEig L k)⁻¹)
      (inv_nonneg.mpr hc₀.le) fun k ↦ by
        rw [abs_of_nonneg (inv_nonneg.mpr (by linarith [boxDirichletEig_nonneg L k]))]
        exact inv_anti₀ hc₀ (by linarith [boxDirichletEig_nonneg L k])) := by
  let M : ℝ := 1 + ∑ i : Fin d, L i
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ i : Fin d, L i := Finset.sum_nonneg fun i _ ↦ (hL i).le
    linarith
  have hM : ∀ i : Fin d, L i ≤ M := fun i ↦ by
    have := Finset.single_le_sum (fun j _ ↦ (hL j).le) (Finset.mem_univ i)
    linarith
  let ε : ℕ → ℝ := fun N ↦ (c₀ + Real.pi ^ 2 * (((N + 1 : ℕ) : ℝ) / M) ^ 2)⁻¹
  refine isCompactOperator_diagMulL2_of_tendsto _ (inv_nonneg.mpr hc₀.le) _ ε
    (fun _ ↦ inv_nonneg.mpr (by positivity)) ?_ fun N k hk ↦ ?_
  · rw [Metric.tendsto_atTop]
    intro δ hδ
    let K : ℕ := Nat.ceil (M / (Real.pi * Real.sqrt δ))
    refine ⟨K, fun N hN ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (inv_nonneg.mpr (by positivity))]
    have hge : M / (Real.pi * Real.sqrt δ) ≤ ((N + 1 : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (hN.trans (Nat.le_succ N)))
    have h1 : (δ⁻¹ : ℝ) < c₀ + Real.pi ^ 2 * (((N + 1 : ℕ) : ℝ) / M) ^ 2 := by
      have hsq_d : 0 < Real.sqrt δ := Real.sqrt_pos.mpr hδ
      have hle : (Real.sqrt δ)⁻¹ ≤ Real.pi * (((N + 1 : ℕ) : ℝ) / M) := by
        have hm := mul_le_mul_of_nonneg_left hge (div_pos Real.pi_pos hM_pos).le
        have heq : (Real.pi / M) * (M / (Real.pi * Real.sqrt δ)) = (Real.sqrt δ)⁻¹ := by
          field_simp [hM_pos.ne', Real.pi_ne_zero, hsq_d.ne']
        rw [heq] at hm
        linarith [show (Real.pi / M) * ((N + 1 : ℕ) : ℝ) = Real.pi * (((N + 1 : ℕ) : ℝ) / M) by
          ring]
      have hsq : δ⁻¹ ≤ Real.pi ^ 2 * (((N + 1 : ℕ) : ℝ) / M) ^ 2 := by
        have := pow_le_pow_left₀ (inv_nonneg.mpr hsq_d.le) hle 2
        rw [inv_pow, Real.sq_sqrt hδ.le] at this
        linarith [show (Real.pi * (((N + 1 : ℕ) : ℝ) / M)) ^ 2 =
          Real.pi ^ 2 * (((N + 1 : ℕ) : ℝ) / M) ^ 2 by ring]
      linarith
    simpa only [inv_inv] using inv_strictAnti₀ (inv_pos.mpr hδ) h1
  · rw [abs_of_nonneg (inv_nonneg.mpr (by linarith [boxDirichletEig_nonneg L k]))]
    exact inv_anti₀ (by positivity)
      (by linarith [boxNeumannEig_tail_ge hL hM hM_pos hk, boxNeumannEig_le_dirichletEig hL k])

/-- **Exact sharp spectral Poincaré–Friedrichs inequality on `Q = Π_i [0, L_i]`**:
`∑' k, u_k² ≤ (λ₁(Q))⁻¹ * ∑' k, λ_k^D u_k²` with the **exact** first Dirichlet eigenvalue
`λ₁(Q) = boxDirichletEig L 0 = π² ∑_i L_i⁻²`!
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 6.5" (relation := adapted)]
theorem spectral_poincare_friedrichs_box {d : ℕ} (hd : 0 < d) (L : Fin d → ℝ)
    (hL : ∀ i, 0 < L i) (u : (Fin d → ℕ) → ℝ)
    (hu2 : Summable (fun k : Fin d → ℕ ↦ u k ^ 2))
    (hgrad : Summable (fun k : Fin d → ℕ ↦ boxDirichletEig L k * u k ^ 2)) :
    ∑' k : Fin d → ℕ, u k ^ 2 ≤
      (boxDirichletEig L 0)⁻¹ * ∑' k : Fin d → ℕ, boxDirichletEig L k * u k ^ 2 := by
  have hlam_pos : 0 < boxDirichletEig L 0 := by
    unfold boxDirichletEig
    refine mul_pos (sq_pos_of_pos Real.pi_pos) ?_
    have i0 : Fin d := ⟨0, hd⟩
    exact lt_of_lt_of_le
      (sq_pos_of_pos (div_pos (by positivity : (0 : ℝ) < ((0 + 1 : ℕ) : ℝ)) (hL i0)))
      (Finset.single_le_sum (fun i _ ↦ sq_nonneg (((0 + 1 : ℕ) : ℝ) / L i)) (Finset.mem_univ i0))
  rw [← tsum_mul_left]
  refine hu2.tsum_le_tsum (fun k ↦ ?_) (hgrad.mul_left _)
  have hle := boxDirichletEig_zero_le hL k
  calc u k ^ 2 = (boxDirichletEig L 0)⁻¹ * (boxDirichletEig L 0 * u k ^ 2) := by
        field_simp [hlam_pos.ne']
    _ ≤ (boxDirichletEig L 0)⁻¹ * (boxDirichletEig L k * u k ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hle (sq_nonneg _))
          (inv_nonneg.mpr hlam_pos.le)

end BoxRellichKondrachov

/-! ### Part B: Geometric Fréchet–Kolmogorov & Rellich–Kondrachov (`W^{1,p}(Ω) ↪↪ L^q(Ω)`) -/

section GeometricRellichKondrachov

/-- Weak `j`-th partial derivative of `u` on `ℝ^d` (`u, g` locally integrable and
`∫ u ∂_j φ = - ∫ g φ` for every `φ ∈ C_c¹(ℝ^d)`). -/
def HasWeakPartialR {d : ℕ} (j : Fin d) (u g : (Fin d → ℝ) → ℝ) : Prop :=
  LocallyIntegrable u volume ∧
  LocallyIntegrable g volume ∧
  ∀ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
    ∫ x, u x * fderiv ℝ φ x (Pi.single j 1) = - ∫ x, g x * φ x

/-- Standard symmetric smooth bump on `Fin d → ℝ` with `rIn = δ / 2`, `rOut = δ`. -/
def rkBump {d : ℕ} (δ : ℝ) (hδ : 0 < δ) : ContDiffBump (0 : Fin d → ℝ) where
  rIn := δ / 2
  rOut := δ
  rIn_pos := by positivity
  rIn_lt_rOut := by linarith

/-- Mollification `η_δ ⋆ u` by the normalized bump `(rkBump δ).normed volume`. -/
def rkMollify {d : ℕ} (δ : ℝ) (hδ : 0 < δ) (u : (Fin d → ℝ) → ℝ) : (Fin d → ℝ) → ℝ :=
  (rkBump (d := d) δ hδ).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] u

lemma rkMollify_apply {d : ℕ} (δ : ℝ) (hδ : 0 < δ) (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    rkMollify δ hδ u x = ∫ y, (rkBump (d := d) δ hδ).normed volume y * u (x - y) := rfl

lemma rkMollify_contDiff {d : ℕ} (δ : ℝ) (hδ : 0 < δ) {u : (Fin d → ℝ) → ℝ}
    (hu : LocallyIntegrable u volume) : ContDiff ℝ 1 (rkMollify δ hδ u) :=
  (rkBump (d := d) δ hδ).hasCompactSupport_normed.contDiff_convolution_left
    (ContinuousLinearMap.lsmul ℝ ℝ) (rkBump (d := d) δ hδ).contDiff_normed hu

lemma rkBump_normed_zero_of_notMem {d : ℕ} (δ : ℝ) (hδ : 0 < δ) {y : Fin d → ℝ}
    (hy : y ∉ Metric.closedBall (0 : Fin d → ℝ) δ) :
    (rkBump (d := d) δ hδ).normed volume y = 0 :=
  image_eq_zero_of_notMem_tsupport fun hm ↦
    hy (by
      rw [(rkBump (d := d) δ hδ).tsupport_normed_eq (μ := volume)] at hm
      exact hm)

/-- Jensen inequality on `ℝ≥0∞` for normalized bump weights:
`(∫ η(y) |F(y)| dy)^p ≤ ∫ η(y) |F(y)|^p dy` for all `1 ≤ p < ∞`. -/
lemma lintegral_rpow_le_of_prob_weight {d : ℕ} {η : (Fin d → ℝ) → ℝ} {p : ℝ} (hp : 1 ≤ p)
    (hη_nn : ∀ y, 0 ≤ η y) (hη_int : Integrable η volume) (hη_one : ∫ y, η y = 1)
    {F : (Fin d → ℝ) → ℝ} (hF : AEMeasurable F volume) :
    (∫⁻ y, ENNReal.ofReal (η y) * ‖F y‖ₑ) ^ p ≤
      ∫⁻ y, ENNReal.ofReal (η y) * ‖F y‖ₑ ^ p := by
  by_cases hp1 : p = 1
  · subst hp1; simp
  · have hplt : 1 < p := lt_of_le_of_ne hp (Ne.symm hp1)
    have hconj : Real.HolderConjugate p (p / (p - 1)) := by
      refine Real.holderConjugate_iff.mpr ⟨hplt, ?_⟩
      field_simp [sub_ne_zero.mpr hplt.ne']; ring
    have hη_m : AEMeasurable (fun y ↦ ENNReal.ofReal (η y)) volume :=
      hη_int.aemeasurable.ennreal_ofReal
    have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj
      (f := fun y ↦ ENNReal.ofReal (η y) ^ (1 / p) * ‖F y‖ₑ)
      (g := fun y ↦ ENNReal.ofReal (η y) ^ (1 / (p / (p - 1))))
      ((hη_m.pow_const _).mul hF.enorm) (hη_m.pow_const _)
    have hL : ∫⁻ y, ENNReal.ofReal (η y) * ‖F y‖ₑ =
        ∫⁻ y, (ENNReal.ofReal (η y) ^ (1 / p) * ‖F y‖ₑ) *
          ENNReal.ofReal (η y) ^ (1 / (p / (p - 1))) :=
      lintegral_congr fun y ↦ by
        have hsum : 1 / p + 1 / (p / (p - 1)) = 1 := by
          field_simp [show p ≠ 0 by linarith, show p - 1 ≠ 0 by linarith]; ring
        rw [mul_right_comm, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
          hsum, ENNReal.rpow_one]
    have hR1 : (∫⁻ y, (ENNReal.ofReal (η y) ^ (1 / p) * ‖F y‖ₑ) ^ p) ^ (1 / p) =
        (∫⁻ y, ENNReal.ofReal (η y) * ‖F y‖ₑ ^ p) ^ (1 / p) := by
      congr 1; exact lintegral_congr fun y ↦ by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith), ← ENNReal.rpow_mul,
          one_div_mul_cancel (by linarith : p ≠ 0), ENNReal.rpow_one]
    have hR2 : (∫⁻ y, (ENNReal.ofReal (η y) ^ (1 / (p / (p - 1)))) ^ (p / (p - 1))) ^
        (1 / (p / (p - 1))) = 1 := by
      have hq : p / (p - 1) ≠ 0 := div_ne_zero (by linarith) (by linarith)
      have hcon : (∫⁻ y, (ENNReal.ofReal (η y) ^ (1 / (p / (p - 1)))) ^ (p / (p - 1))) =
          ∫⁻ y, ENNReal.ofReal (η y) := lintegral_congr fun y ↦ by
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hq, ENNReal.rpow_one]
      rw [hcon, ← ofReal_integral_eq_lintegral_ofReal hη_int (Eventually.of_forall hη_nn),
        hη_one, ENNReal.ofReal_one, ENNReal.one_rpow]
    change ∫⁻ a, (ENNReal.ofReal (η a) ^ (1 / p) * ‖F a‖ₑ) *
        ENNReal.ofReal (η a) ^ (1 / (p / (p - 1))) ≤ _ at h1
    rw [← hL, hR1, hR2, mul_one] at h1
    have hp_le := ENNReal.rpow_le_rpow h1 (by linarith : 0 ≤ p)
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel (by linarith : p ≠ 0), ENNReal.rpow_one] at hp_le

/-- `L^p` contraction of mollification for all `1 ≤ p < ∞`:
`eLpNorm (rkMollify δ u) p volume ≤ eLpNorm u p volume`. -/
lemma rkMollify_eLpNorm_le {d : ℕ} (δ : ℝ) (hδ : 0 < δ) {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hptop : p ≠ ⊤) {u : (Fin d → ℝ) → ℝ} (hu : MemLp u p volume) :
    eLpNorm (rkMollify δ hδ u) p volume ≤ eLpNorm u p volume := by
  let η : (Fin d → ℝ) → ℝ := (rkBump (d := d) δ hδ).normed volume
  let um : (Fin d → ℝ) → ℝ := hu.aestronglyMeasurable.mk u
  have hum_m : Measurable um := hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hum_ae : u =ᵐ[volume] um := hu.aestronglyMeasurable.ae_eq_mk
  have hη_nn : ∀ y, 0 ≤ η y := (rkBump (d := d) δ hδ).nonneg_normed
  have hη_int : Integrable η volume := (rkBump (d := d) δ hδ).integrable_normed
  have hη_one : ∫ y, η y = 1 := (rkBump (d := d) δ hδ).integral_normed
  have hη_c : Continuous η := (rkBump (d := d) δ hδ).continuous_normed
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one hp1).ne' hptop
  have hp_ge1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hptop hp1
  have hconv_eq : ∀ x, rkMollify δ hδ u x = rkMollify δ hδ um x := fun x ↦ by
    refine integral_congr_ae ?_
    filter_upwards [(volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae_eq_comp
      hum_ae] with y hy
    exact congrArg (η y * ·) hy
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (lt_of_lt_of_le zero_lt_one hp1).ne' hptop
        (rkMollify_contDiff δ hδ (hu.locallyIntegrable hp1)).continuous.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (lt_of_lt_of_le zero_lt_one hp1).ne' hptop
        hu.aestronglyMeasurable]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  have hm_prod : AEMeasurable
      (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦ ENNReal.ofReal (η q.2) * ‖um (q.1 - q.2)‖ₑ ^ p.toReal)
      (volume.prod volume) :=
    (((hη_c.comp continuous_snd).measurable.ennreal_ofReal).mul
      ((hum_m.comp (measurable_fst.sub measurable_snd)).enorm.pow_const p.toReal)).aemeasurable
  calc ∫⁻ x, ‖rkMollify δ hδ u x‖ₑ ^ p.toReal
      = ∫⁻ x, ‖rkMollify δ hδ um x‖ₑ ^ p.toReal := lintegral_congr fun x ↦ by rw [hconv_eq x]
    _ ≤ ∫⁻ x, (∫⁻ y, ENNReal.ofReal (η y) * ‖um (x - y)‖ₑ) ^ p.toReal := by
        refine lintegral_mono fun x ↦ ENNReal.rpow_le_rpow ?_ hp_pos.le
        rw [rkMollify_apply]
        calc ‖∫ y, η y * um (x - y)‖ₑ
            ≤ ∫⁻ y, ‖η y * um (x - y)‖ₑ := enorm_integral_le_lintegral_enorm _
          _ = ∫⁻ y, ENNReal.ofReal (η y) * ‖um (x - y)‖ₑ :=
              lintegral_congr fun y ↦ by rw [enorm_mul, Real.enorm_eq_ofReal (hη_nn y)]
    _ ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (η y) * ‖um (x - y)‖ₑ ^ p.toReal :=
        lintegral_mono fun x ↦ lintegral_rpow_le_of_prob_weight hp_ge1 hη_nn hη_int hη_one
          (hum_m.comp (measurable_const.sub measurable_id)).aemeasurable
    _ = ∫⁻ y, ∫⁻ x, ENNReal.ofReal (η y) * ‖um (x - y)‖ₑ ^ p.toReal :=
        lintegral_lintegral_swap hm_prod
    _ = ∫⁻ y, ENNReal.ofReal (η y) * ∫⁻ z, ‖um z‖ₑ ^ p.toReal :=
        lintegral_congr fun y ↦ by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_sub_right_eq_self (fun z ↦ ‖um z‖ₑ ^ p.toReal) y]
    _ = (∫⁻ y, ENNReal.ofReal (η y)) * ∫⁻ z, ‖um z‖ₑ ^ p.toReal :=
        lintegral_mul_const _ (hη_c.measurable.ennreal_ofReal)
    _ = ∫⁻ z, ‖um z‖ₑ ^ p.toReal := by
        rw [← ofReal_integral_eq_lintegral_ofReal hη_int (Eventually.of_forall hη_nn),
          hη_one, ENNReal.ofReal_one, one_mul]
    _ = ∫⁻ z, ‖u z‖ₑ ^ p.toReal :=
        lintegral_congr_ae (hum_ae.symm.mono fun z hz ↦ by dsimp only; rw [hz])

/-- Uniform `L^p` approximation by mollification: if
`∀ y ∈ ball 0 δ, eLpNorm (u(· - y) - u) p volume ≤ ω`, then
`eLpNorm (rkMollify δ u - u) p volume ≤ ω`. -/
lemma rkMollify_sub_eLpNorm_le {d : ℕ} (δ : ℝ) (hδ : 0 < δ) {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hptop : p ≠ ⊤) {u : (Fin d → ℝ) → ℝ} (hu : MemLp u p volume)
    {ω : ℝ≥0∞} (hω : ∀ y ∈ Metric.ball (0 : Fin d → ℝ) δ,
      eLpNorm (fun x ↦ u (x - y) - u x) p volume ≤ ω) :
    eLpNorm (fun x ↦ rkMollify δ hδ u x - u x) p volume ≤ ω := by
  let η : (Fin d → ℝ) → ℝ := (rkBump (d := d) δ hδ).normed volume
  let um : (Fin d → ℝ) → ℝ := hu.aestronglyMeasurable.mk u
  have hum_m : Measurable um := hu.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hum_ae : u =ᵐ[volume] um := hu.aestronglyMeasurable.ae_eq_mk
  have hη_nn : ∀ y, 0 ≤ η y := (rkBump (d := d) δ hδ).nonneg_normed
  have hη_int : Integrable η volume := (rkBump (d := d) δ hδ).integrable_normed
  have hη_one : ∫ y, η y = 1 := (rkBump (d := d) δ hδ).integral_normed
  have hη_c : Continuous η := (rkBump (d := d) δ hδ).continuous_normed
  have hη_sup : ∀ y, y ∉ Metric.ball (0 : Fin d → ℝ) δ → η y = 0 := fun y hy ↦ by
    by_contra hne
    have hmem : y ∈ Function.support η := hne
    rw [(rkBump (d := d) δ hδ).support_normed_eq (μ := volume)] at hmem
    exact hy hmem
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one hp1).ne' hptop
  have hp_ge1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hptop hp1
  have hm_prod : AEMeasurable
      (fun q : (Fin d → ℝ) × (Fin d → ℝ) ↦
        ENNReal.ofReal (η q.2) * ‖um (q.1 - q.2) - um q.1‖ₑ ^ p.toReal)
      (volume.prod volume) :=
    (((hη_c.comp continuous_snd).measurable.ennreal_ofReal).mul
      (((hum_m.comp (measurable_fst.sub measurable_snd)).sub
        (hum_m.comp measurable_fst)).enorm.pow_const p.toReal)).aemeasurable
  have hconv_eq : ∀ x, rkMollify δ hδ u x = rkMollify δ hδ um x := fun x ↦ by
    refine integral_congr_ae ?_
    filter_upwards [(volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae_eq_comp
      hum_ae] with y hy
    exact congrArg (η y * ·) hy
  have hpt : ∀ x, ‖rkMollify δ hδ um x - um x‖ₑ ≤
      ∫⁻ y, ENNReal.ofReal (η y) * ‖um (x - y) - um x‖ₑ := fun x ↦ by
    have hη_u_int : Integrable (fun y ↦ η y * um (x - y)) volume := by
      have hK := ((rkBump (d := d) δ hδ).hasCompactSupport_normed (μ := volume)).isCompact
      have hu_sub : IntegrableOn (fun y ↦ um (x - y)) (tsupport η) volume := by
        have hcomp := (volume.measurePreserving_sub_left x).integrableOn_comp_preimage
          (f := um) (MeasurableEquiv.subLeft x).measurableEmbedding
          (s := (fun y ↦ x - y) '' tsupport η)
        have hui : IntegrableOn um ((fun y ↦ x - y) '' tsupport η) volume :=
          ((hu.ae_eq hum_ae).locallyIntegrable hp1).integrableOn_isCompact
            (hK.image (continuous_const.sub continuous_id))
        exact (hcomp.mpr hui).mono_set (subset_preimage_image _ _)
      obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hη_c.continuousOn
      have hdom : Integrable ((tsupport η).indicator fun y ↦ max M 0 * ‖um (x - y)‖) volume :=
        (integrable_indicator_iff hK.isClosed.measurableSet).mpr
          ((Integrable.norm hu_sub).const_mul (max M 0))
      refine hdom.mono'
        (hη_c.measurable.mul (hum_m.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
        (Eventually.of_forall fun y ↦ by
          by_cases hy : y ∈ tsupport η
          · rw [Set.indicator_of_mem hy, norm_mul]
            exact mul_le_mul_of_nonneg_right ((hM y hy).trans (le_max_left _ _)) (norm_nonneg _)
          · rw [Set.indicator_of_notMem hy, image_eq_zero_of_notMem_tsupport hy]; simp)
    have hsub : rkMollify δ hδ um x - um x = ∫ y, η y * (um (x - y) - um x) := by
      rw [rkMollify_apply]
      conv_lhs =>
        rw [← show ∫ y, η y * um x = um x by rw [integral_mul_const, hη_one, one_mul]]
      rw [← integral_sub hη_u_int (hη_int.mul_const _)]
      exact integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
    rw [hsub]
    exact (enorm_integral_le_lintegral_enorm _).trans_eq
      (lintegral_congr fun y ↦ by rw [enorm_mul, Real.enorm_eq_ofReal (hη_nn y)])
  have hsub_ae : (fun x ↦ rkMollify δ hδ u x - u x) =ᵐ[volume]
      fun x ↦ rkMollify δ hδ um x - um x :=
    hum_ae.mono fun x hx ↦ by dsimp only; rw [hconv_eq x, hx]
  have hum_loc : LocallyIntegrable um volume := (hu.ae_eq hum_ae).locallyIntegrable hp1
  rw [eLpNorm_congr_ae hsub_ae,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (f := fun x ↦ rkMollify δ hδ um x - um x)
      (lt_of_lt_of_le zero_lt_one hp1).ne' hptop
      ((rkMollify_contDiff δ hδ hum_loc).continuous.aestronglyMeasurable.sub
        hum_m.aestronglyMeasurable)]
  have hlint : ∫⁻ x, ‖rkMollify δ hδ um x - um x‖ₑ ^ p.toReal ≤ ω ^ p.toReal := by
    calc ∫⁻ x, ‖rkMollify δ hδ um x - um x‖ₑ ^ p.toReal
        ≤ ∫⁻ x, (∫⁻ y, ENNReal.ofReal (η y) * ‖um (x - y) - um x‖ₑ) ^ p.toReal :=
          lintegral_mono fun x ↦ ENNReal.rpow_le_rpow (hpt x) hp_pos.le
      _ ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal (η y) * ‖um (x - y) - um x‖ₑ ^ p.toReal :=
          lintegral_mono fun x ↦ lintegral_rpow_le_of_prob_weight hp_ge1 hη_nn hη_int hη_one
            ((hum_m.comp (measurable_const.sub measurable_id)).sub measurable_const).aemeasurable
      _ = ∫⁻ y, ∫⁻ x, ENNReal.ofReal (η y) * ‖um (x - y) - um x‖ₑ ^ p.toReal :=
          lintegral_lintegral_swap hm_prod
      _ = ∫⁻ y in Metric.ball (0 : Fin d → ℝ) δ,
            ENNReal.ofReal (η y) * ∫⁻ x, ‖um (x - y) - um x‖ₑ ^ p.toReal := by
          rw [← lintegral_indicator measurableSet_ball]
          refine lintegral_congr fun y ↦ ?_
          by_cases hy : y ∈ Metric.ball (0 : Fin d → ℝ) δ
          · rw [Set.indicator_of_mem hy, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          · rw [Set.indicator_of_notMem hy, hη_sup y hy]; simp
      _ ≤ ∫⁻ y in Metric.ball (0 : Fin d → ℝ) δ, ENNReal.ofReal (η y) * ω ^ p.toReal := by
          refine setLIntegral_mono' measurableSet_ball fun y hy ↦ by
            gcongr
            have h := hω y hy
            have hae_y : (fun x ↦ um (x - y) - um x) =ᵐ[volume] fun x ↦ u (x - y) - u x := by
              have hsh_ae : (fun x ↦ um (x - y)) =ᵐ[volume] fun x ↦ u (x - y) :=
                ((MeasureTheory.measurePreserving_add_right volume
                  (-y)).quasiMeasurePreserving.ae_eq_comp hum_ae.symm).mono fun x hx ↦ by
                  simpa [sub_eq_add_neg] using hx
              filter_upwards [hsh_ae, hum_ae.symm] with x h1 h2
              rw [h1, h2]
            rw [← eLpNorm_congr_ae hae_y,
              eLpNorm_eq_lintegral_rpow_enorm_toReal (f := fun x ↦ um (x - y) - um x)
                (lt_of_lt_of_le zero_lt_one hp1).ne' hptop
                ((hum_m.comp (measurable_id.sub measurable_const)).sub hum_m).aestronglyMeasurable]
              at h
            have hp' := ENNReal.rpow_le_rpow h hp_pos.le
            rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at hp'
      _ = (∫⁻ y in Metric.ball (0 : Fin d → ℝ) δ, ENNReal.ofReal (η y)) * ω ^ p.toReal :=
          lintegral_mul_const _ (hη_c.measurable.ennreal_ofReal)
      _ = ω ^ p.toReal := by
          have h1 : ∫⁻ y in Metric.ball (0 : Fin d → ℝ) δ, ENNReal.ofReal (η y) = 1 := by
            rw [← lintegral_indicator measurableSet_ball,
              show (Metric.ball (0 : Fin d → ℝ) δ).indicator (fun y ↦ ENNReal.ofReal (η y)) =
                fun y ↦ ENNReal.ofReal (η y) from funext fun y ↦ by
                  by_cases hy : y ∈ Metric.ball (0 : Fin d → ℝ) δ
                  · simp [hy]
                  · simp [hy, hη_sup y hy],
              ← ofReal_integral_eq_lintegral_ofReal hη_int (Eventually.of_forall hη_nn),
              hη_one, ENNReal.ofReal_one]
          rw [h1, one_mul]
  have hp' := ENNReal.rpow_le_rpow hlint (by positivity : 0 ≤ 1 / p.toReal)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one] at hp'

/-- **Fréchet–Kolmogorov Compactness Theorem on `L^p(ℝ^d)`** (`1 ≤ p < ∞`, all `d ≥ 1`,
Evans §5.7 / Brezis Theorem 4.26): every `L^p`-bounded, `L^p`-equitranslational sequence
supported in a bounded set `closedBall 0 R` has an `L^p`-convergent subsequence.
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Theorem 4.26 (Fréchet–Kolmogorov)" (relation := adapted)]
theorem frechet_kolmogorov_compact_lp {d : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    {R M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M)
    {u : ℕ → (Fin d → ℝ) → ℝ}
    (hmem : ∀ n, MemLp (u n) p volume)
    (hsupp : ∀ n x, x ∉ Metric.closedBall (0 : Fin d → ℝ) R → u n x = 0)
    (hbdd : ∀ n, eLpNorm (u n) p volume ≤ ENNReal.ofReal M)
    (htrans : ∀ ε > 0, ∃ δ > 0, ∀ h : Fin d → ℝ, ‖h‖ < δ →
      ∀ n, eLpNorm (fun x ↦ u n (x + h) - u n x) p volume ≤ ENNReal.ofReal ε) :
    ∃ (g : (Fin d → ℝ) → ℝ) (σ : ℕ → ℕ),
      MemLp g p volume ∧ StrictMono σ ∧
      Tendsto (fun k ↦ eLpNorm (fun x ↦ u (σ k) x - g x) p volume) atTop (𝓝 0) := by
  classical
  have _ := hR
  have : Fact (1 ≤ p) := ⟨hp1⟩
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one hp1).ne' hptop
  -- Compact domain `K₁ := closedBall 0 (R + 1)` supports `rkMollify δ (u n)` for all `0 < δ ≤ 1`.
  let K₁ : Set (Fin d → ℝ) := Metric.closedBall (0 : Fin d → ℝ) (R + 1)
  have : CompactSpace K₁ := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 (R + 1))
  let δ : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1)⁻¹
  have hδ_pos : ∀ m, 0 < δ m := fun m ↦ by dsimp [δ]; positivity
  have hδ_le1 : ∀ m, δ m ≤ 1 := fun m ↦
    inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
  have hsupp_m : ∀ m n x, x ∉ K₁ → rkMollify (δ m) (hδ_pos m) (u n) x = 0 := fun m n x hx ↦ by
    rw [rkMollify_apply]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ Metric.closedBall (0 : Fin d → ℝ) (δ m)
    · have hu0 : u n (x - y) = 0 := hsupp n (x - y) fun hm ↦ hx <| by
        rw [Metric.mem_closedBall, dist_zero_right] at hm hy ⊢
        calc ‖x‖ = ‖(x - y) + y‖ := by congr 1; abel
          _ ≤ ‖x - y‖ + ‖y‖ := norm_add_le _ _
          _ ≤ R + δ m := add_le_add hm hy
          _ ≤ R + 1 := add_le_add le_rfl (hδ_le1 m)
      simp [hu0]
    · simp [rkBump_normed_zero_of_notMem (δ m) (hδ_pos m) hy]
  -- Pointwise `L¹` bound via Hölder (`p` on `u n` and `1` on `K₁`) gives uniform bound & Lip!
  have hL1_le : ∀ n, ∫ x, |u n x| ≤ M * volume.real K₁ ^ (1 - 1 / p.toReal) := fun n ↦ by
    have hK_fin : volume K₁ < ⊤ := (isCompact_closedBall 0 (R + 1)).measure_lt_top
    have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := volume.restrict K₁) (f := u n) hp1
    have heq_l : eLpNorm (u n) 1 volume = eLpNorm (u n) 1 (volume.restrict K₁) := by
      have : u n = K₁.indicator (u n) := funext fun x ↦ by
        by_cases hx : x ∈ K₁
        · simp [hx]
        · rw [Set.indicator_of_notMem hx, hsupp n x fun hm ↦ hx (Metric.closedBall_subset_closedBall
            (by linarith) hm)]
      conv_lhs => rw [this]
      exact eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_closedBall
    have heq_r : eLpNorm (u n) p (volume.restrict K₁) ≤ ENNReal.ofReal M :=
      (eLpNorm_mono_measure (u n) Measure.restrict_le_self).trans (hbdd n)
    have hbd_enn : eLpNorm (u n) 1 volume ≤
        ENNReal.ofReal M * volume K₁ ^ (1 / (1 : ℝ) - 1 / p.toReal) := by
      rw [heq_l]
      have h1' := h1 ((hmem n).aestronglyMeasurable.mono_measure Measure.restrict_le_self)
      simp only [Measure.restrict_apply_univ, ENNReal.toReal_one] at h1'
      exact h1'.trans (by gcongr)
    have hfi : Integrable (u n) volume := by
      have hu_ind : u n = K₁.indicator (u n) := funext fun x ↦ by
        by_cases hx : x ∈ K₁
        · simp [hx]
        · rw [Set.indicator_of_notMem hx, hsupp n x fun hm ↦ hx (Metric.closedBall_subset_closedBall
            (by linarith) hm)]
      have : IsFiniteMeasure (volume.restrict K₁) := ⟨by simpa using hK_fin⟩
      rw [hu_ind]
      exact (integrable_indicator_iff measurableSet_closedBall).mpr
        (((hmem n).mono_measure Measure.restrict_le_self).integrable hp1)
    rw [eLpNorm_one_eq_lintegral_enorm,
      show ∫⁻ x, ‖u n x‖ₑ = ENNReal.ofReal (∫ x, |u n x|) from by
        rw [ofReal_integral_eq_lintegral_ofReal hfi.abs
          (Eventually.of_forall fun _ ↦ abs_nonneg _)]
        exact lintegral_congr fun x ↦ by rw [Real.enorm_eq_ofReal_abs],
      show volume K₁ = ENNReal.ofReal (volume.real K₁) from
        (ENNReal.ofReal_toReal hK_fin.ne).symm,
      show ENNReal.ofReal (volume.real K₁) ^ (1 / (1 : ℝ) - 1 / p.toReal) =
        ENNReal.ofReal (volume.real K₁ ^ (1 / (1 : ℝ) - 1 / p.toReal)) from
        by
          rw [ENNReal.ofReal_rpow_of_nonneg MeasureTheory.measureReal_nonneg (by
            have : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hptop hp1
            have : 1 / p.toReal ≤ 1 := by rwa [div_le_one hp_pos]
            linarith)],
      ← ENNReal.ofReal_mul hM] at hbd_enn
    · rw [show (1 / (1 : ℝ) : ℝ) = 1 by norm_num] at hbd_enn
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hbd_enn
    · exact (hmem n).aestronglyMeasurable
  set L1M : ℝ := M * volume.real K₁ ^ (1 - 1 / p.toReal)
  -- For any fixed `m : ℕ`, `{rkMollify (δ m) (u n)}` is relatively compact in `C_b(K₁, ℝ)`.
  have harzela : ∀ m : ℕ, ∀ (τ : ℕ → ℕ),
      ∃ ρ : ℕ → ℕ, StrictMono ρ ∧
        ∃ F : K₁ →ᵇ ℝ, Tendsto (fun k ↦
          eLpNorm (fun x ↦ rkMollify (δ m) (hδ_pos m) (u (τ (ρ k))) x -
            if hx : x ∈ K₁ then F ⟨x, hx⟩ else 0) p volume) atTop (𝓝 0) := by
    intro m τ
    let η := (rkBump (d := d) (δ m) (hδ_pos m)).normed volume
    have hη_c : Continuous η := (rkBump (d := d) (δ m) (hδ_pos m)).continuous_normed
    have hη_c1 : ContDiff ℝ 1 η := (rkBump (d := d) (δ m) (hδ_pos m)).contDiff_normed
    have hη_cs : HasCompactSupport η := (rkBump (d := d) (δ m) (hδ_pos m)).hasCompactSupport_normed
    obtain ⟨Bη, hBη⟩ := hη_cs.isCompact.exists_bound_of_continuousOn hη_c.continuousOn
    have hη_bd : ∀ y, |η y| ≤ max Bη 0 := fun y ↦ by
      by_cases hy : y ∈ tsupport η
      · exact (show |η y| ≤ Bη by simpa [Real.norm_eq_abs] using hBη y hy).trans (le_max_left _ _)
      · rw [image_eq_zero_of_notMem_tsupport hy, abs_zero]; exact le_max_right _ _
    obtain ⟨Lη, hLη⟩ := (hη_cs.fderiv ℝ).isCompact.exists_bound_of_continuousOn
      (hη_c1.continuous_fderiv one_ne_zero).continuousOn
    have hη_lip : ∀ x x' : Fin d → ℝ, |η x - η x'| ≤ max Lη 0 * ‖x - x'‖ := fun x x' ↦ by
      have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := univ) (f := η)
        (C := max Lη 0)
        (fun z _ ↦ hη_c1.differentiable one_ne_zero z)
        (fun z _ ↦ by
          by_cases hz : z ∈ tsupport (fderiv ℝ η)
          · exact (hLη z hz).trans (le_max_left Lη 0)
          · rw [image_eq_zero_of_notMem_tsupport hz, norm_zero]; exact le_max_right Lη 0)
        convex_univ (mem_univ x') (mem_univ x)
      simpa [Real.norm_eq_abs] using hmvt
    have hu_int : ∀ n, Integrable (u n) volume := fun n ↦ by
      have hu_ind : u n = K₁.indicator (u n) := funext fun x ↦ by
        by_cases hx : x ∈ K₁
        · simp [hx]
        · rw [Set.indicator_of_notMem hx, hsupp n x fun hm ↦ hx (Metric.closedBall_subset_closedBall
            (by linarith) hm)]
      have : IsFiniteMeasure (volume.restrict K₁) :=
        ⟨by simpa using (isCompact_closedBall (0 : Fin d → ℝ) (R + 1)).measure_lt_top⟩
      rw [hu_ind]
      exact (integrable_indicator_iff measurableSet_closedBall).mpr
        (((hmem n).mono_measure Measure.restrict_le_self).integrable hp1)
    let B : ℝ := max Bη 0 * L1M
    let fseq : ℕ → K₁ →ᵇ ℝ := fun k ↦
      BoundedContinuousFunction.mkOfCompact
        ⟨fun x : K₁ ↦ rkMollify (δ m) (hδ_pos m) (u (τ k)) x.1,
          (rkMollify_contDiff (δ m) (hδ_pos m)
            ((hmem (τ k)).locallyIntegrable hp1)).continuous.comp continuous_subtype_val⟩
    have hf_bd : ∀ k (x : K₁), fseq k x ∈ Icc (-B) B := fun k x ↦ by
      have habs : |rkMollify (δ m) (hδ_pos m) (u (τ k)) x.1| ≤ B := by
        rw [rkMollify_apply]
        calc |∫ y, η y * u (τ k) (x.1 - y)|
            ≤ ∫ y, |η y * u (τ k) (x.1 - y)| := abs_integral_le_integral_abs
          _ ≤ ∫ y, max Bη 0 * |u (τ k) (x.1 - y)| := by
              refine integral_mono ?_
                (((volume.measurePreserving_sub_left x.1).integrable_comp_emb
                  (MeasurableEquiv.subLeft x.1).measurableEmbedding).mpr (hu_int (τ k))
                  |>.abs.const_mul _)
                fun y ↦ by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hη_bd y) (abs_nonneg _)
              exact (((volume.measurePreserving_sub_left x.1).integrable_comp_emb
                (MeasurableEquiv.subLeft x.1).measurableEmbedding).mpr (hu_int (τ k))
                |>.abs.const_mul (max Bη 0)).mono'
                (continuous_abs.comp_aestronglyMeasurable (hη_c.aestronglyMeasurable.mul
                  ((hu_int (τ k)).aestronglyMeasurable.comp_quasiMeasurePreserving
                    (volume.measurePreserving_sub_left x.1).quasiMeasurePreserving)))
                (Eventually.of_forall fun y ↦ by
                  rw [Real.norm_eq_abs, abs_abs, abs_mul]
                  exact mul_le_mul_of_nonneg_right (hη_bd y) (abs_nonneg _))
          _ = max Bη 0 * ∫ z, |u (τ k) z| := by
              rw [integral_const_mul, integral_sub_left_eq_self (fun z ↦ |u (τ k) z|) volume x.1]
          _ ≤ B := mul_le_mul_of_nonneg_left (hL1_le (τ k)) (le_max_right _ _)
      exact abs_le.mp (by simpa [fseq] using habs)
    let L : ℝ := max Lη 0 * L1M
    have hf_lip : ∀ k (x x' : K₁), |fseq k x - fseq k x'| ≤ L * dist x x' := fun k x x' ↦ by
      have hcov : ∀ z : Fin d → ℝ, rkMollify (δ m) (hδ_pos m) (u (τ k)) z =
          ∫ y, η (z - y) * u (τ k) y := fun z ↦ by
        rw [rkMollify_apply, ← integral_sub_left_eq_self
          (fun y ↦ η (z - y) * u (τ k) y) volume z]
        exact integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only; rw [sub_sub_cancel])
      have hi_z : ∀ z : Fin d → ℝ, Integrable (fun y ↦ η (z - y) * u (τ k) y) volume := fun z ↦
        ((hu_int (τ k)).abs.const_mul (max Bη 0)).mono'
          ((hη_c.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
            (hu_int (τ k)).aestronglyMeasurable)
          (Eventually.of_forall fun y ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact mul_le_mul_of_nonneg_right (hη_bd _) (abs_nonneg _))
      change |rkMollify (δ m) (hδ_pos m) (u (τ k)) x.1 -
          rkMollify (δ m) (hδ_pos m) (u (τ k)) x'.1| ≤ _
      rw [hcov x.1, hcov x'.1, ← integral_sub (hi_z x.1) (hi_z x'.1)]
      calc |∫ y, (η (x.1 - y) * u (τ k) y - η (x'.1 - y) * u (τ k) y)|
          ≤ ∫ y, |(η (x.1 - y) - η (x'.1 - y)) * u (τ k) y| :=
            abs_integral_le_integral_abs.trans_eq
              (integral_congr_ae (Eventually.of_forall fun y ↦ by ring_nf))
        _ ≤ ∫ y, (max Lη 0 * ‖x.1 - x'.1‖) * |u (τ k) y| := by
            refine integral_mono ?_ ((hu_int (τ k)).abs.const_mul _) fun y ↦ ?_
            · exact ((hu_int (τ k)).abs.const_mul (max Lη 0 * ‖x.1 - x'.1‖)).mono'
                (continuous_abs.comp_aestronglyMeasurable
                  (((hη_c.comp (continuous_const.sub continuous_id)).sub
                    (hη_c.comp (continuous_const.sub continuous_id))).aestronglyMeasurable.mul
                    (hu_int (τ k)).aestronglyMeasurable))
                (Eventually.of_forall fun y ↦ by
                  rw [Real.norm_eq_abs, abs_abs, abs_mul]
                  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
                  simpa [sub_sub_sub_cancel_right] using hη_lip (x.1 - y) (x'.1 - y))
            · rw [abs_mul]
              refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
              simpa [sub_sub_sub_cancel_right] using hη_lip (x.1 - y) (x'.1 - y)
        _ = (max Lη 0 * ‖x.1 - x'.1‖) * ∫ y, |u (τ k) y| := integral_const_mul _ _
        _ ≤ (max Lη 0 * ‖x.1 - x'.1‖) * L1M :=
            mul_le_mul_of_nonneg_left (hL1_le (τ k)) (by positivity)
        _ = L * dist x x' := by rw [show dist x x' = ‖x.1 - x'.1‖ from dist_eq_norm x.1 x'.1]; ring
    let A : Set (K₁ →ᵇ ℝ) := closure (range fseq)
    have hA_in : ∀ (f : K₁ →ᵇ ℝ) (x : K₁), f ∈ A → f x ∈ Icc (-B) B := fun f x hf ↦ by
      have hcl : IsClosed {g : K₁ →ᵇ ℝ | g x ∈ Icc (-B) B} :=
        isClosed_Icc.preimage (BoundedContinuousFunction.evalCLM ℝ x).continuous
      exact closure_minimal (by rintro _ ⟨k, rfl⟩; exact hf_bd k x) hcl hf
    have hA_eq : Equicontinuous ((↑) : A → K₁ → ℝ) := by
      intro x
      refine Metric.equicontinuousAt_iff.mpr fun ε hε ↦ ?_
      refine ⟨ε / (L + 1), by positivity, fun x' hx' ⟨f, hf⟩ ↦ ?_⟩
      have hle : |f x' - f x| ≤ L * dist x' x := by
        have hcl : IsClosed {g : K₁ →ᵇ ℝ | |g x' - g x| ≤ L * dist x' x} :=
          isClosed_le ((((BoundedContinuousFunction.evalCLM ℝ x').continuous).sub
            ((BoundedContinuousFunction.evalCLM ℝ x).continuous)).abs) continuous_const
        exact closure_minimal (by rintro _ ⟨k, rfl⟩; exact hf_lip k x' x) hcl hf
      have hL_nn : 0 ≤ L := by dsimp [L, L1M]; positivity
      rw [Real.dist_eq, abs_sub_comm]
      calc |f x' - f x| ≤ L * dist x' x := hle
        _ ≤ (L + 1) * dist x' x := by nlinarith [dist_nonneg (x := x') (y := x)]
        _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hx' (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
    have hA_comp : IsCompact A :=
      BoundedContinuousFunction.arzela_ascoli₂ (Icc (-B) B) isCompact_Icc A isClosed_closure
        hA_in hA_eq
    obtain ⟨F, _, ρ, hρ_m, hρ_lim⟩ :=
      hA_comp.isSeqCompact (fun k ↦ subset_closure (mem_range_self k))
    refine ⟨ρ, hρ_m, F, ?_⟩
    have hK_fin : volume K₁ < ⊤ := (isCompact_closedBall 0 (R + 1)).measure_lt_top
    refine ENNReal.tendsto_nhds_zero.mpr fun ε hε ↦ ?_
    by_cases hε_top : ε = ⊤
    · subst hε_top; exact Eventually.of_forall fun _ ↦ le_top
    have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
    set cK : ℝ := (volume.real K₁) ^ (1 / p.toReal) + 1
    have hcK_pos : 0 < cK := by positivity
    have hev := Metric.tendsto_atTop.mp hρ_lim (ε.toReal / cK) (by positivity)
    obtain ⟨N, hN⟩ := hev
    refine Filter.eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
    have hsup : ∀ x : K₁, |fseq (ρ k) x - F x| ≤ ε.toReal / cK := fun x ↦
      (BoundedContinuousFunction.dist_coe_le_dist x).trans (hN k hk).le
    have hm_F_k : AEStronglyMeasurable (fun x ↦ rkMollify (δ m) (hδ_pos m) (u (τ (ρ k))) x -
          (if hx : x ∈ K₁ then F ⟨x, hx⟩ else 0)) volume := by
      refine (rkMollify_contDiff (δ m) (hδ_pos m)
        ((hmem (τ (ρ k))).locallyIntegrable hp1)).continuous.aestronglyMeasurable.sub ?_
      rw [show (fun x ↦ if hx : x ∈ K₁ then F ⟨x, hx⟩ else 0) =
        K₁.indicator (fun x ↦ if hx : x ∈ K₁ then F ⟨x, hx⟩ else 0) from funext fun x ↦ by
          by_cases hx : x ∈ K₁ <;> simp [hx]]
      refine (aestronglyMeasurable_indicator_iff measurableSet_closedBall).mpr ?_
      exact (continuousOn_iff_continuous_domRestrict.mpr (F.continuous.congr fun x ↦ by
        change F x = if hx : x.1 ∈ K₁ then F ⟨x.1, hx⟩ else 0; simp [x.2])).aestronglyMeasurable
        measurableSet_closedBall
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (lt_of_lt_of_le zero_lt_one hp1).ne' hptop hm_F_k]
    have hlin : ∫⁻ x, ‖rkMollify (δ m) (hδ_pos m) (u (τ (ρ k))) x -
          (if hx : x ∈ K₁ then F ⟨x, hx⟩ else 0)‖ₑ ^ p.toReal ≤
        ∫⁻ x in K₁, ENNReal.ofReal (ε.toReal / cK) ^ p.toReal := by
      rw [← lintegral_indicator measurableSet_closedBall]
      refine lintegral_mono fun x ↦ ?_
      by_cases hx : x ∈ K₁
      · rw [Set.indicator_of_mem hx, dite_eq_left hx]
        refine ENNReal.rpow_le_rpow ?_ hp_pos.le
        rw [Real.enorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal (hsup ⟨x, hx⟩)
      · rw [Set.indicator_of_notMem hx, dite_eq_right hx, hsupp_m m (τ (ρ k)) x hx]; simp [hp_pos]
    calc (∫⁻ x, _ ^ p.toReal) ^ (1 / p.toReal)
        ≤ (∫⁻ _ in K₁, ENNReal.ofReal (ε.toReal / cK) ^ p.toReal) ^ (1 / p.toReal) :=
          ENNReal.rpow_le_rpow hlin (by positivity)
      _ = ENNReal.ofReal (ε.toReal / cK) * volume K₁ ^ (1 / p.toReal) := by
          rw [setLIntegral_const, ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
      _ = ENNReal.ofReal ((ε.toReal / cK) * volume.real K₁ ^ (1 / p.toReal)) := by
          rw [show volume K₁ = ENNReal.ofReal (volume.real K₁) from
            (ENNReal.ofReal_toReal hK_fin.ne).symm,
            show ENNReal.ofReal (volume.real K₁) ^ (1 / p.toReal) =
              ENNReal.ofReal (volume.real K₁ ^ (1 / p.toReal)) from by
              rw [ENNReal.ofReal_rpow_of_nonneg MeasureTheory.measureReal_nonneg (by positivity)],
            ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal ε.toReal := ENNReal.ofReal_le_ofReal <| by
          have h1 : (volume.real K₁) ^ (1 / p.toReal) ≤ cK := by dsimp [cK]; linarith
          calc (ε.toReal / cK) * volume.real K₁ ^ (1 / p.toReal)
              ≤ (ε.toReal / cK) * cK := mul_le_mul_of_nonneg_left h1 (by positivity)
            _ = ε.toReal := div_mul_cancel₀ ε.toReal hcK_pos.ne'
      _ = ε := ENNReal.ofReal_toReal hε_top
  -- Cantor diagonalization across `m : ℕ`.
  let seqRec : ℕ → (ℕ → ℕ) :=
    Nat.rec (Classical.choose (harzela 0 id)) fun m prev ↦
      prev ∘ Classical.choose (harzela (m + 1) prev)
  have hseq_mono : ∀ m, StrictMono (seqRec m) := fun m ↦ by
    induction m with
    | zero => exact (Classical.choose_spec (harzela 0 id)).1
    | succ m ih => exact ih.comp (Classical.choose_spec (harzela (m + 1) (seqRec m))).1
  have hseq_sub : ∀ m, ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ seqRec (m + 1) = seqRec m ∘ ρ := fun m ↦
    ⟨Classical.choose (harzela (m + 1) (seqRec m)),
      (Classical.choose_spec (harzela (m + 1) (seqRec m))).1, rfl⟩
  have hseq_conv : ∀ m, ∃ F : K₁ →ᵇ ℝ, Tendsto (fun k ↦
      eLpNorm (fun x ↦ rkMollify (δ m) (hδ_pos m) (u (seqRec m k)) x -
        if hx : x ∈ K₁ then F ⟨x, hx⟩ else 0) p volume) atTop (𝓝 0) := fun m ↦ by
    cases m with
    | zero => exact (Classical.choose_spec (harzela 0 id)).2
    | succ m => exact (Classical.choose_spec (harzela (m + 1) (seqRec m))).2
  let σ : ℕ → ℕ := fun k ↦ seqRec k k
  have hσ_mono : StrictMono σ := strictMono_nat_of_lt_succ fun k ↦ by
    obtain ⟨ρ, hρ_m, hρ_eq⟩ := hseq_sub k
    change seqRec k k < seqRec (k + 1) (k + 1)
    rw [hρ_eq]
    exact hseq_mono k (lt_of_lt_of_le (Nat.lt_succ_self k) (hρ_m.id_le (k + 1)))
  -- Prove `fun k ↦ (hmem (σ k)).toLp (u (σ k))` is Cauchy in complete `Lp ℝ p volume`.
  have hσ_tail : ∀ m, ∃ τ : ℕ → ℕ, ∀ k, m ≤ k → σ k = seqRec m (τ k) ∧ k ≤ τ k := by
    intro m
    have haux : ∀ r : ℕ, ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ seqRec (m + r) = seqRec m ∘ ρ := fun r ↦ by
      induction r with
      | zero => exact ⟨id, strictMono_id, rfl⟩
      | succ r ih =>
        obtain ⟨ρ₁, h1, heq1⟩ := ih
        obtain ⟨ρ₂, h2, heq2⟩ := hseq_sub (m + r)
        refine ⟨ρ₁ ∘ ρ₂, h1.comp h2, ?_⟩
        rw [show m + (r + 1) = (m + r) + 1 by omega, heq2, heq1]; rfl
    choose ρ hρ_m hρ_eq using haux
    refine ⟨fun k ↦ ρ (k - m) k, fun k hmk ↦ ⟨?_, (hρ_m (k - m)).id_le k⟩⟩
    have := congrFun (hρ_eq (k - m)) k
    simpa [σ, Nat.add_sub_of_le hmk] using this
  let ulp : ℕ → Lp ℝ p volume := fun k ↦ (hmem (σ k)).toLp (u (σ k))
  have hcauchy : CauchySeq ulp := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨δ₀, hδ₀_pos, hδ₀_mod⟩ := htrans (ε / 5) (by positivity)
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ₀)
    have hδm_lt : δ m < δ₀ := by
      dsimp [δ]
      rw [inv_lt_comm₀ (by positivity) hδ₀_pos]
      rw [one_div] at hm; linarith
    obtain ⟨F, hF_lim⟩ := hseq_conv m
    obtain ⟨τ, hτ⟩ := hσ_tail m
    have hF_ev := (ENNReal.tendsto_nhds_zero.mp hF_lim)
      (ENNReal.ofReal (ε / 5)) (by positivity)
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hF_ev
    refine ⟨max m N₀, fun k hk l hl ↦ ?_⟩
    have hkm : m ≤ k := (le_max_left _ _).trans hk
    have hlm : m ≤ l := (le_max_left _ _).trans hl
    have hkN : N₀ ≤ τ k := ((le_max_right _ _).trans hk).trans (hτ k hkm).2
    have hlN : N₀ ≤ τ l := ((le_max_right _ _).trans hl).trans (hτ l hlm).2
    rw [dist_eq_norm, Lp.norm_def]
    refine ENNReal.toReal_lt_of_lt_ofReal ?_
    have hsub_ae : ⇑(ulp k - ulp l) =ᵐ[volume] fun x ↦ u (σ k) x - u (σ l) x := by
      filter_upwards [Lp.coeFn_sub (ulp k) (ulp l), (hmem (σ k)).coeFn_toLp,
        (hmem (σ l)).coeFn_toLp] with x hs h1 h2
      rw [hs, Pi.sub_apply, h1, h2]
    rw [eLpNorm_congr_ae hsub_ae]
    let fF : (Fin d → ℝ) → ℝ := fun x ↦ if hx : x ∈ K₁ then F ⟨x, hx⟩ else 0
    have ha1 : eLpNorm (fun x ↦ u (σ k) x - rkMollify (δ m) (hδ_pos m) (u (σ k)) x) p volume ≤
        ENNReal.ofReal (ε / 5) := by
      have h := rkMollify_sub_eLpNorm_le (δ m) (hδ_pos m) hp1 hptop (hmem (σ k)) fun y hy ↦ by
        have hny : ‖-y‖ < δ₀ := by
          rw [norm_neg]
          exact lt_trans (by simpa [Metric.mem_ball, dist_zero_right] using hy) hδm_lt
        simpa [sub_eq_add_neg] using hδ₀_mod (-y) hny (σ k)
      have heq : (fun x ↦ u (σ k) x - rkMollify (δ m) (hδ_pos m) (u (σ k)) x) =
          -(fun x ↦ rkMollify (δ m) (hδ_pos m) (u (σ k)) x - u (σ k) x) :=
        funext fun x ↦ by simp
      rw [heq, eLpNorm_neg]; exact h
    have ha4 : eLpNorm (fun x ↦ rkMollify (δ m) (hδ_pos m) (u (σ l)) x - u (σ l) x) p volume ≤
        ENNReal.ofReal (ε / 5) :=
      rkMollify_sub_eLpNorm_le (δ m) (hδ_pos m) hp1 hptop (hmem (σ l)) fun y hy ↦ by
        have hny : ‖-y‖ < δ₀ := by
          rw [norm_neg]
          exact lt_trans (by simpa [Metric.mem_ball, dist_zero_right] using hy) hδm_lt
        simpa [sub_eq_add_neg] using hδ₀_mod (-y) hny (σ l)
    have ha2 : eLpNorm (fun x ↦ rkMollify (δ m) (hδ_pos m) (u (σ k)) x - fF x) p volume ≤
        ENNReal.ofReal (ε / 5) := by
      rw [(hτ k hkm).1]; exact hN₀ (τ k) hkN
    have ha3 : eLpNorm (fun x ↦ fF x - rkMollify (δ m) (hδ_pos m) (u (σ l)) x) p volume ≤
        ENNReal.ofReal (ε / 5) := by
      have heq : (fun x ↦ fF x - rkMollify (δ m) (hδ_pos m) (u (σ l)) x) =
          -(fun x ↦ rkMollify (δ m) (hδ_pos m) (u (σ l)) x - fF x) := funext fun x ↦ by simp
      rw [heq, eLpNorm_neg, (hτ l hlm).1]; exact hN₀ (τ l) hlN
    have hm_u : ∀ i, AEStronglyMeasurable (fun x ↦ u (σ i) x -
        rkMollify (δ m) (hδ_pos m) (u (σ i)) x) volume := fun i ↦
      (hmem (σ i)).aestronglyMeasurable.sub
        (rkMollify_contDiff (δ m) (hδ_pos m) ((hmem (σ i)).locallyIntegrable hp1)
          |>.continuous.aestronglyMeasurable)
    have hm_fF : AEStronglyMeasurable fF volume := by
      have heq : fF = K₁.indicator fF := funext fun x ↦ by
        by_cases hx : x ∈ K₁ <;> simp [fF, hx]
      rw [heq]
      have hcon : ContinuousOn fF K₁ :=
        continuousOn_iff_continuous_domRestrict.mpr (F.continuous.congr fun x ↦ by
          change F x = if hx : x.1 ∈ K₁ then F ⟨x.1, hx⟩ else 0; simp [x.2])
      exact (aestronglyMeasurable_indicator_iff measurableSet_closedBall).mpr
        (hcon.aestronglyMeasurable measurableSet_closedBall)
    have hm_F : ∀ i, AEStronglyMeasurable (fun x ↦
        rkMollify (δ m) (hδ_pos m) (u (σ i)) x - fF x) volume := fun i ↦
      (rkMollify_contDiff (δ m) (hδ_pos m) ((hmem (σ i)).locallyIntegrable hp1)
        |>.continuous.aestronglyMeasurable).sub hm_fF
    have hsplit : (fun x ↦ u (σ k) x - u (σ l) x) =
        ((fun x ↦ u (σ k) x - rkMollify (δ m) (hδ_pos m) (u (σ k)) x) +
         (fun x ↦ rkMollify (δ m) (hδ_pos m) (u (σ k)) x - fF x)) +
        ((fun x ↦ fF x - rkMollify (δ m) (hδ_pos m) (u (σ l)) x) +
         (fun x ↦ rkMollify (δ m) (hδ_pos m) (u (σ l)) x - u (σ l) x)) :=
      funext fun x ↦ by dsimp only [Pi.add_apply, Pi.neg_apply]; ring
    rw [hsplit]
    calc eLpNorm _ p volume
        ≤ eLpNorm _ p volume + eLpNorm _ p volume :=
          eLpNorm_add_le hp1
      _ ≤ (eLpNorm _ p volume + eLpNorm _ p volume) +
            (eLpNorm _ p volume + eLpNorm _ p volume) :=
          add_le_add (eLpNorm_add_le hp1)
            (eLpNorm_add_le hp1)
      _ ≤ (ENNReal.ofReal (ε / 5) + ENNReal.ofReal (ε / 5)) +
            (ENNReal.ofReal (ε / 5) + ENNReal.ofReal (ε / 5)) :=
          add_le_add (add_le_add ha1 ha2) (add_le_add ha3 ha4)
      _ = ENNReal.ofReal (4 * ε / 5) := by
          have h2 : ENNReal.ofReal (ε / 5) + ENNReal.ofReal (ε / 5) =
              ENNReal.ofReal (2 * ε / 5) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
          rw [h2, ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
      _ < ENNReal.ofReal ε := ENNReal.ofReal_lt_ofReal_iff hε |>.mpr (by linarith)
  obtain ⟨g_lp, hg_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨g_lp, σ, Lp.memLp g_lp, hσ_mono, ?_⟩
  have ht := tendsto_iff_norm_sub_tendsto_zero.mp hg_lim
  have heq : (fun k ↦ eLpNorm (fun x ↦ u (σ k) x - g_lp x) p volume) =
      fun k ↦ ENNReal.ofReal ‖ulp k - g_lp‖ := funext fun k ↦ by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
    exact eLpNorm_congr_ae (by
      filter_upwards [Lp.coeFn_sub (ulp k) g_lp, (hmem (σ k)).coeFn_toLp] with x hs h1
      rw [hs, Pi.sub_apply, h1])
  rw [heq]
  simpa [Function.comp_def, ENNReal.ofReal_zero] using
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht

/-- Partial derivative commutes with `rkMollify` for weak derivatives on `ℝ^d`. -/
lemma HasWeakPartialR.rkMollify_pDeriv {d : ℕ} {j : Fin d} {u g : (Fin d → ℝ) → ℝ}
    (hw : HasWeakPartialR j u g) (δ : ℝ) (hδ : 0 < δ) (x : Fin d → ℝ) :
    fderiv ℝ (rkMollify δ hδ u) x (Pi.single j 1) = rkMollify δ hδ g x := by
  let η : (Fin d → ℝ) → ℝ := (rkBump (d := d) δ hδ).normed volume
  have hη_c1 : ContDiff ℝ 1 η := (rkBump (d := d) δ hδ).contDiff_normed
  have hη_cs : HasCompactSupport η := (rkBump (d := d) δ hδ).hasCompactSupport_normed
  have hfd := hη_cs.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hη_c1 hw.1 x
  have hpd : fderiv ℝ (rkMollify δ hδ u) x (Pi.single j 1) =
      ∫ y, fderiv ℝ η y (Pi.single j 1) * u (x - y) := by
    unfold rkMollify; rw [hfd.fderiv]
    have hcont_fd : Continuous (fderiv ℝ η) := hη_c1.continuous_fderiv one_ne_zero
    have hcs_fd : HasCompactSupport (fderiv ℝ η) := hη_cs.fderiv ℝ
    have hint_fd : Integrable (fun y ↦
        (ContinuousLinearMap.lsmul ℝ ℝ).precompL (Fin d → ℝ)
          (fderiv ℝ η y) (u (x - y))) volume := by
      let Kη := tsupport (fderiv ℝ η)
      have hKη : IsCompact Kη := hcs_fd.isCompact
      have hcomp := (volume.measurePreserving_sub_left x).integrableOn_comp_preimage
        (f := u) (MeasurableEquiv.subLeft x).measurableEmbedding (s := (fun y ↦ x - y) '' Kη)
      have hui : IntegrableOn u ((fun y ↦ x - y) '' Kη) volume :=
        hw.1.integrableOn_isCompact (hKη.image (continuous_const.sub continuous_id))
      have hu_sub : IntegrableOn (fun y ↦ u (x - y)) Kη volume := by
        exact (hcomp.mpr hui).mono_set (subset_preimage_image _ _)
      obtain ⟨M, hM⟩ := hKη.exists_bound_of_continuousOn hcont_fd.continuousOn
      have hdom : Integrable (Kη.indicator fun y ↦ max M 0 * ‖u (x - y)‖) volume :=
        (integrable_indicator_iff hKη.isClosed.measurableSet).mpr
          (hu_sub.norm.const_mul (max M 0))
      let Aop : (Fin d → ℝ) → (ℝ →L[ℝ] (Fin d → ℝ) →L[ℝ] ℝ) :=
        fun y ↦ (ContinuousLinearMap.lsmul ℝ ℝ).precompL (Fin d → ℝ) (fderiv ℝ η y)
      have hAop_c : Continuous Aop :=
        ((ContinuousLinearMap.lsmul ℝ ℝ).precompL (Fin d → ℝ)).continuous.comp hcont_fd
      have hclm : AEStronglyMeasurable (fun y ↦ Aop y (u (x - y))) volume := by
        have heq : (fun y ↦ Aop y (u (x - y))) = fun y ↦ (u (x - y)) • fderiv ℝ η y :=
          funext fun y ↦ by ext v; simp [Aop, mul_comm]
        rw [heq]
        exact (hw.1.aestronglyMeasurable.comp_quasiMeasurePreserving
          (volume.measurePreserving_sub_left x).quasiMeasurePreserving).smul
            hcont_fd.aestronglyMeasurable
      refine hdom.mono' hclm
        (Eventually.of_forall fun y ↦ by
          by_cases hy : y ∈ Kη
          · rw [Set.indicator_of_mem hy]
            have hbd : ‖fderiv ℝ η y‖ ≤ max M 0 := (hM y hy).trans (le_max_left _ _)
            refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_).trans
              (mul_le_mul_of_nonneg_right hbd (norm_nonneg _))
            change ‖fderiv ℝ η y v * u (x - y)‖ ≤ _
            rw [norm_mul]
            calc ‖fderiv ℝ η y v‖ * ‖u (x - y)‖
                ≤ (‖fderiv ℝ η y‖ * ‖v‖) * ‖u (x - y)‖ :=
                  mul_le_mul_of_nonneg_right ((fderiv ℝ η y).le_opNorm v) (norm_nonneg _)
              _ = ‖fderiv ℝ η y‖ * ‖u (x - y)‖ * ‖v‖ := by ring
          · rw [Set.indicator_of_notMem hy, image_eq_zero_of_notMem_tsupport hy]; simp)
    change (∫ y, (ContinuousLinearMap.lsmul ℝ ℝ).precompL (Fin d → ℝ)
      (fderiv ℝ η y) (u (x - y))) (Pi.single j 1) = _
    rw [ContinuousLinearMap.integral_apply hint_fd]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ rfl)
  let φ : (Fin d → ℝ) → ℝ := fun z ↦ η (x - z)
  have hφ_c1 : ContDiff ℝ 1 φ := hη_c1.comp (contDiff_const.sub contDiff_id)
  have hφ_cs : HasCompactSupport φ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x δ) fun z hz ↦ by
      have : x - z ∈ tsupport η := subset_tsupport η hz
      rw [(rkBump (d := d) δ hδ).tsupport_normed_eq (μ := volume)] at this
      rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
      exact show ‖x - z‖ ≤ δ by simpa [rkBump, Metric.mem_closedBall, dist_zero_right] using this
  have hpd_φ : ∀ z, fderiv ℝ φ z (Pi.single j 1) = - fderiv ℝ η (x - z) (Pi.single j 1) :=
    fun z ↦ by
      have h1 : HasFDerivAt φ
          ((fderiv ℝ η (x - z)).comp (-ContinuousLinearMap.id ℝ (Fin d → ℝ))) z :=
        (hη_c1.differentiable one_ne_zero (x - z)).hasFDerivAt.comp z
          ((hasFDerivAt_const x z).sub (hasFDerivAt_id z) |>.congr_fderiv (by simp))
      rw [h1.fderiv]; simp
  calc fderiv ℝ (rkMollify δ hδ u) x (Pi.single j 1)
      = ∫ y, fderiv ℝ η y (Pi.single j 1) * u (x - y) := hpd
    _ = - ∫ y, u (x - y) * fderiv ℝ φ (x - y) (Pi.single j 1) := by
        rw [← integral_neg]
        exact integral_congr_ae (Eventually.of_forall fun y ↦ by
          dsimp only; rw [hpd_φ (x - y), sub_sub_cancel]; ring)
    _ = - ∫ z, u z * fderiv ℝ φ z (Pi.single j 1) := by
        rw [(volume.measurePreserving_sub_left x).integral_comp
          (MeasurableEquiv.subLeft x).measurableEmbedding
          (fun z ↦ u z * fderiv ℝ φ z (Pi.single j 1))]
    _ = ∫ z, g z * φ z := by rw [hw.2.2 φ hφ_c1 hφ_cs, neg_neg]
    _ = ∫ y, g (x - y) * φ (x - y) :=
        ((volume.measurePreserving_sub_left x).integral_comp
          (MeasurableEquiv.subLeft x).measurableEmbedding (fun z ↦ g z * φ z)).symm
    _ = rkMollify δ hδ g x := by
        rw [rkMollify_apply]
        exact integral_congr_ae (Eventually.of_forall fun y ↦ by
          dsimp [φ]; rw [sub_sub_cancel, mul_comm])

/-- **Uniform `L^p` translation bound for weak `W^{1,p}(ℝ^d)` functions** (`1 ≤ p < ∞`):
`eLpNorm (fun x ↦ u (x + h) - u x) p volume ≤ ‖h‖ * ∑ i, eLpNorm (g i) p volume`.
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Proposition 9.3 (Difference quotients)" (relation := adapted)]
theorem eLpNorm_sub_translate_le_weak {d : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    {u : (Fin d → ℝ) → ℝ} {g : Fin d → (Fin d → ℝ) → ℝ}
    (hu : MemLp u p volume) (hg : ∀ i, MemLp (g i) p volume)
    (hw : ∀ i, HasWeakPartialR i u (g i)) (h : Fin d → ℝ) :
    eLpNorm (fun x ↦ u (x + h) - u x) p volume ≤
      ENNReal.ofReal ‖h‖ * ∑ i : Fin d, eLpNorm (g i) p volume := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one hp1).ne' hptop
  have hp_ge1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hptop hp1
  let δ : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1)⁻¹
  have hδ_pos : ∀ m, 0 < δ m := fun m ↦ by dsimp [δ]; positivity
  have hδ_lim : Tendsto δ atTop (𝓝 0) :=
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
      |>.congr fun m ↦ by simp [δ]
  -- Smooth bound for each mollified `u_m := rkMollify (δ m) u`.
  have hbd_m : ∀ m : ℕ, eLpNorm (fun x ↦ rkMollify (δ m) (hδ_pos m) u (x + h) -
      rkMollify (δ m) (hδ_pos m) u x) p volume ≤
      ENNReal.ofReal ‖h‖ * ∑ i : Fin d, eLpNorm (g i) p volume := fun m ↦ by
    let um := rkMollify (δ m) (hδ_pos m) u
    have hum_c1 : ContDiff ℝ 1 um := rkMollify_contDiff (δ m) (hδ_pos m) (hu.locallyIntegrable hp1)
    let G : (Fin d → ℝ) → ℝ := fun z ↦ ∑ i : Fin d, |rkMollify (δ m) (hδ_pos m) (g i) z|
    have hpt : ∀ x, ‖um (x + h) - um x‖ₑ ≤ ENNReal.ofReal ‖h‖ *
        ∫⁻ t in Icc (0 : ℝ) 1, ‖G (x + t • h)‖ₑ := fun x ↦ by
      have hftc : um (x + h) - um x =
          ∫ t in (0 : ℝ)..1, fderiv ℝ um (x + t • h) h := by
        have hd : ∀ t ∈ uIcc (0 : ℝ) 1,
            HasDerivAt (fun s : ℝ ↦ um (x + s • h)) (fderiv ℝ um (x + t • h) h) t := fun t _ ↦ by
          have h1 := (hum_c1.differentiable one_ne_zero (x + t • h)).hasFDerivAt
          have h2 : HasDerivAt (fun s : ℝ ↦ x + s • h) h t := by
            simpa using ((hasDerivAt_id t).smul_const h).const_add x
          exact h1.comp_hasDerivAt t h2
        have hc : Continuous (fun t : ℝ ↦ fderiv ℝ um (x + t • h) h) :=
          ((hum_c1.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply continuous_const
        simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          (hc.intervalIntegrable _ _)).symm
      have hfd_le : ∀ z, |fderiv ℝ um z h| ≤ ‖h‖ * G z := fun z ↦ by
        have hdecomp : h = ∑ i : Fin d, h i • Pi.single i (1 : ℝ) := by
          ext j; simp [Pi.single_apply]
        calc |fderiv ℝ um z h|
            = |∑ i : Fin d, h i * fderiv ℝ um z (Pi.single i 1)| := by
                conv_lhs => rw [hdecomp]
                simp [map_sum, map_smul, smul_eq_mul]
          _ ≤ ∑ i : Fin d, |h i| * |fderiv ℝ um z (Pi.single i 1)| :=
                (Finset.abs_sum_le_sum_abs _ _).trans_eq
                  (Finset.sum_congr rfl fun i _ ↦ abs_mul _ _)
          _ ≤ ∑ i : Fin d, ‖h‖ * |rkMollify (δ m) (hδ_pos m) (g i) z| :=
                Finset.sum_le_sum fun i _ ↦ by
                  rw [(hw i).rkMollify_pDeriv (δ m) (hδ_pos m) z]
                  exact mul_le_mul_of_nonneg_right (norm_le_pi_norm h i) (abs_nonneg _)
          _ = ‖h‖ * G z := (Finset.mul_sum _ _ _).symm
      rw [hftc, intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
      calc ‖∫ t in Icc (0 : ℝ) 1, fderiv ℝ um (x + t • h) h‖ₑ
          ≤ ∫⁻ t in Icc (0 : ℝ) 1, ‖fderiv ℝ um (x + t • h) h‖ₑ :=
            enorm_integral_le_lintegral_enorm _
        _ ≤ ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal ‖h‖ * ‖G (x + t • h)‖ₑ :=
            setLIntegral_mono' measurableSet_Icc fun t _ ↦ by
              rw [Real.enorm_eq_ofReal_abs, Real.enorm_eq_ofReal_abs,
                abs_of_nonneg (show 0 ≤ G (x + t • h) from
                  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
                ← ENNReal.ofReal_mul (norm_nonneg h)]
              exact ENNReal.ofReal_le_ofReal (hfd_le _)
        _ = ENNReal.ofReal ‖h‖ * ∫⁻ t in Icc (0 : ℝ) 1, ‖G (x + t • h)‖ₑ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    have hG_m : Continuous G := continuous_finsetSum _ fun i _ ↦
      (rkMollify_contDiff (δ m) (hδ_pos m) ((hg i).locallyIntegrable hp1)).continuous.abs
    have hG_lp : eLpNorm G p volume ≤ ∑ i : Fin d, eLpNorm (g i) p volume := by
      have hG_eq : G = ∑ i : Fin d, fun z ↦ |rkMollify (δ m) (hδ_pos m) (g i) z| :=
        funext fun z ↦ by simp [G]
      rw [hG_eq]
      calc eLpNorm (∑ i : Fin d, fun z ↦ |rkMollify (δ m) (hδ_pos m) (g i) z|) p volume
          ≤ ∑ i : Fin d, eLpNorm (fun z ↦ |rkMollify (δ m) (hδ_pos m) (g i) z|) p volume :=
            eLpNorm_sum_le hp1
        _ = ∑ i : Fin d, eLpNorm (rkMollify (δ m) (hδ_pos m) (g i)) p volume :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (lt_of_lt_of_le zero_lt_one hp1).ne' hptop
                  (rkMollify_contDiff (δ m) (hδ_pos m)
                    ((hg i).locallyIntegrable hp1)).continuous.abs.aestronglyMeasurable,
                eLpNorm_eq_lintegral_rpow_enorm_toReal (lt_of_lt_of_le zero_lt_one hp1).ne' hptop
                  (rkMollify_contDiff (δ m) (hδ_pos m)
                    ((hg i).locallyIntegrable hp1)).continuous.aestronglyMeasurable]
              congr 1; exact lintegral_congr fun z ↦ by simp
        _ ≤ ∑ i : Fin d, eLpNorm (g i) p volume :=
            Finset.sum_le_sum fun i _ ↦ rkMollify_eLpNorm_le (δ m) (hδ_pos m) hp1 hptop (hg i)
    -- Jensen on `[0, 1]` + Tonelli + translation invariance.
    have hjensen : ∀ x, (∫⁻ t in Icc (0 : ℝ) 1, ‖G (x + t • h)‖ₑ) ^ p.toReal ≤
        ∫⁻ t in Icc (0 : ℝ) 1, ‖G (x + t • h)‖ₑ ^ p.toReal := fun x ↦ by
      by_cases hp1' : p.toReal = 1
      · simp [hp1']
      · have hplt : 1 < p.toReal := lt_of_le_of_ne hp_ge1 (Ne.symm hp1')
        have hconj : Real.HolderConjugate p.toReal (p.toReal / (p.toReal - 1)) := by
          refine Real.holderConjugate_iff.mpr ⟨hplt, ?_⟩
          field_simp [sub_ne_zero.mpr hplt.ne']; ring
        have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Icc (0 : ℝ) 1)) hconj
          (f := fun t ↦ ‖G (x + t • h)‖ₑ) (g := fun _ ↦ (1 : ℝ≥0∞))
          ((hG_m.comp (by fun_prop)).measurable.enorm.aemeasurable) aemeasurable_const
        have hvol1 : volume (Icc (0 : ℝ) 1) = 1 := by simp [Real.volume_Icc]
        simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, setLIntegral_one, hvol1] at h1
        have hp' := ENNReal.rpow_le_rpow h1 hp_pos.le
        rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at hp'
    have hm_prod : AEMeasurable
        (fun q : (Fin d → ℝ) × ℝ ↦ ‖G (q.1 + q.2 • h)‖ₑ ^ p.toReal)
        (volume.prod (volume.restrict (Icc (0 : ℝ) 1))) :=
      (hG_m.comp (by fun_prop)).measurable.enorm.pow_const p.toReal |>.aemeasurable
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (f := fun x ↦ um (x + h) - um x)
      (lt_of_lt_of_le zero_lt_one hp1).ne' hptop
      ((hum_c1.continuous.comp (continuous_id.add continuous_const)).sub
        hum_c1.continuous).aestronglyMeasurable]
    have hlint : ∫⁻ x, ‖um (x + h) - um x‖ₑ ^ p.toReal ≤
        ENNReal.ofReal ‖h‖ ^ p.toReal * (∫⁻ z, ‖G z‖ₑ ^ p.toReal) := by
      calc ∫⁻ x, ‖um (x + h) - um x‖ₑ ^ p.toReal
          ≤ ∫⁻ x, ENNReal.ofReal ‖h‖ ^ p.toReal *
              (∫⁻ t in Icc (0 : ℝ) 1, ‖G (x + t • h)‖ₑ) ^ p.toReal :=
            lintegral_mono fun x ↦ by
              rw [← ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le]
              exact ENNReal.rpow_le_rpow (hpt x) hp_pos.le
        _ ≤ ENNReal.ofReal ‖h‖ ^ p.toReal *
              ∫⁻ x, ∫⁻ t in Icc (0 : ℝ) 1, ‖G (x + t • h)‖ₑ ^ p.toReal := by
            rw [← lintegral_const_mul' _ _
              (ENNReal.rpow_ne_top_of_nonneg hp_pos.le ENNReal.ofReal_ne_top)]
            exact lintegral_mono fun x ↦ by gcongr; exact hjensen x
        _ = ENNReal.ofReal ‖h‖ ^ p.toReal *
              ∫⁻ t in Icc (0 : ℝ) 1, ∫⁻ x, ‖G (x + t • h)‖ₑ ^ p.toReal := by
            congr 1; exact lintegral_lintegral_swap hm_prod
        _ = ENNReal.ofReal ‖h‖ ^ p.toReal * ∫⁻ z, ‖G z‖ₑ ^ p.toReal := by
            congr 1
            have hsh : ∀ t : ℝ, ∫⁻ x, ‖G (x + t • h)‖ₑ ^ p.toReal =
                ∫⁻ z, ‖G z‖ₑ ^ p.toReal := fun t ↦
              lintegral_add_right_eq_self (fun z ↦ ‖G z‖ₑ ^ p.toReal) (t • h)
            simp_rw [hsh]
            rw [setLIntegral_const, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, mul_one]
    have hp' := ENNReal.rpow_le_rpow hlint (by positivity : 0 ≤ 1 / p.toReal)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one,
      ← eLpNorm_eq_lintegral_rpow_enorm_toReal (lt_of_lt_of_le zero_lt_one hp1).ne' hptop
        hG_m.aestronglyMeasurable] at hp'
    exact hp'.trans (by gcongr)
  -- Pass `m → ∞` using a.e. convergence `rkMollify (δ m) u → u` + Fatou's lemma!
  have hae : ∀ᵐ x ∂volume, Tendsto (fun m ↦ rkMollify (δ m) (hδ_pos m) u x) atTop (𝓝 (u x)) :=
    ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
      (φ := fun m ↦ rkBump (d := d) (δ m) (hδ_pos m)) (K := 2) hδ_lim
      (Eventually.of_forall fun m ↦ by dsimp [rkBump]; linarith) (hu.locallyIntegrable hp1)
  have hae_sh : ∀ᵐ x ∂volume,
      Tendsto (fun m ↦ rkMollify (δ m) (hδ_pos m) u (x + h)) atTop (𝓝 (u (x + h))) :=
    (MeasureTheory.measurePreserving_add_right volume h).quasiMeasurePreserving.ae hae
  have hfatou : ∫⁻ x, ‖u (x + h) - u x‖ₑ ^ p.toReal ≤
      liminf (fun m ↦ ∫⁻ x, ‖rkMollify (δ m) (hδ_pos m) u (x + h) -
        rkMollify (δ m) (hδ_pos m) u x‖ₑ ^ p.toReal) atTop := by
    have hcongr : (fun x ↦ ‖u (x + h) - u x‖ₑ ^ p.toReal) =ᵐ[volume]
        fun x ↦ liminf (fun m ↦ ‖rkMollify (δ m) (hδ_pos m) u (x + h) -
          rkMollify (δ m) (hδ_pos m) u x‖ₑ ^ p.toReal) atTop := by
      filter_upwards [hae_sh, hae] with x h1 h2
      have ht := (ENNReal.continuous_rpow_const (y := p.toReal)).tendsto _ |>.comp (h1.sub h2).enorm
      exact ht.liminf_eq.symm
    rw [lintegral_congr_ae hcongr]
    exact lintegral_liminf_le fun m ↦
      ((rkMollify_contDiff (δ m) (hδ_pos m) (hu.locallyIntegrable hp1)).continuous.comp
        (continuous_id.add continuous_const) |>.sub
        (rkMollify_contDiff (δ m) (hδ_pos m) (hu.locallyIntegrable hp1)).continuous
        |>.enorm.measurable).pow_const p.toReal
  have hlim_le : liminf (fun m ↦ ∫⁻ x, ‖rkMollify (δ m) (hδ_pos m) u (x + h) -
      rkMollify (δ m) (hδ_pos m) u x‖ₑ ^ p.toReal) atTop ≤
      (ENNReal.ofReal ‖h‖ * ∑ i : Fin d, eLpNorm (g i) p volume) ^ p.toReal :=
    liminf_le_of_frequently_le' (Eventually.of_forall fun m ↦ by
      have hm := hbd_m m
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal
        (f := fun x ↦ rkMollify (δ m) (hδ_pos m) u (x + h) - rkMollify (δ m) (hδ_pos m) u x)
        (lt_of_lt_of_le zero_lt_one hp1).ne' hptop
        (((rkMollify_contDiff (δ m) (hδ_pos m) (hu.locallyIntegrable hp1)).continuous.comp
          (continuous_id.add continuous_const)).sub
          (rkMollify_contDiff (δ m) (hδ_pos m)
            (hu.locallyIntegrable hp1)).continuous).aestronglyMeasurable] at hm
      have hp' := ENNReal.rpow_le_rpow hm hp_pos.le
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one] at hp').frequently
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (f := fun x ↦ u (x + h) - u x)
    (lt_of_lt_of_le zero_lt_one hp1).ne' hptop
    ((hu.aestronglyMeasurable.comp_quasiMeasurePreserving
      (MeasureTheory.measurePreserving_add_right volume h).quasiMeasurePreserving).sub
      hu.aestronglyMeasurable)]
  have hp' := ENNReal.rpow_le_rpow (hfatou.trans hlim_le) (by positivity : 0 ≤ 1 / p.toReal)
  rwa [← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one] at hp'

/-- **Geometric Rellich–Kondrachov Compact Embedding `W^{1,p}_0(Ω) ↪↪ L^p(Ω)`**
(Evans §5.7 Theorem 1 / Brezis Theorem 9.16): for ANY bounded measurable `Ω ⊆ closedBall 0 R`,
ANY `d ≥ 1`, ANY `1 ≤ p < ∞`, and ANY bounded sequence `(u_n)` in `W^{1,p}(ℝ^d)` vanishing outside
`Ω` (with weak gradient `g_n`), there exist `v ∈ L^p(Ω)` (vanishing outside `Ω`) and a strictly
increasing subsequence `σ` such that `eLpNorm (u (σ k) - v) p volume → 0`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 5.7, Theorem 1 (Rellich–Kondrachov)" (relation := adapted)]
theorem rellich_kondrachov_w1p_lp {d : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    {Ω : Set (Fin d → ℝ)} (hΩ : MeasurableSet Ω) {R M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hΩ_bdd : Ω ⊆ Metric.closedBall (0 : Fin d → ℝ) R)
    {u : ℕ → (Fin d → ℝ) → ℝ} {g : ℕ → Fin d → (Fin d → ℝ) → ℝ}
    (hu_mem : ∀ n, MemLp (u n) p volume)
    (hg_mem : ∀ n i, MemLp (g n i) p volume)
    (hweak : ∀ n i, HasWeakPartialR i (u n) (g n i))
    (hsupp : ∀ n x, x ∉ Ω → u n x = 0)
    (hbdd_u : ∀ n, eLpNorm (u n) p volume ≤ ENNReal.ofReal M)
    (hbdd_g : ∀ n, ∑ i : Fin d, eLpNorm (g n i) p volume ≤ ENNReal.ofReal M) :
    ∃ (v : (Fin d → ℝ) → ℝ) (σ : ℕ → ℕ),
      MemLp v p volume ∧ (∀ᵐ x ∂volume, x ∉ Ω → v x = 0) ∧ StrictMono σ ∧
      Tendsto (fun k ↦ eLpNorm (fun x ↦ u (σ k) x - v x) p volume) atTop (𝓝 0) := by
  obtain ⟨v, σ, hv_mem, hσ_mono, hconv⟩ := frechet_kolmogorov_compact_lp hp1 hptop hR hM
    hu_mem (fun n x hx ↦ hsupp n x fun hm ↦ hx (hΩ_bdd hm)) hbdd_u
    (fun ε hε ↦ ⟨ε / (M + 1), by positivity, fun h hh n ↦ by
      refine (eLpNorm_sub_translate_le_weak hp1 hptop (hu_mem n) (hg_mem n) (hweak n) h).trans ?_
      refine (show ENNReal.ofReal ‖h‖ * ∑ i : Fin d, eLpNorm (g n i) p volume ≤
        ENNReal.ofReal ‖h‖ * ENNReal.ofReal M by gcongr; exact hbdd_g n).trans ?_
      rw [← ENNReal.ofReal_mul (norm_nonneg h)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc ‖h‖ * M ≤ ‖h‖ * (M + 1) := by nlinarith [norm_nonneg h]
        _ ≤ (ε / (M + 1)) * (M + 1) := mul_le_mul_of_nonneg_right hh.le (by positivity)
        _ = ε := div_mul_cancel₀ ε (by positivity)⟩)
  -- Show `v = 0` a.e. outside `Ω` (since `eLpNorm v p (Ωᶜ) ≤ eLpNorm (u (σ k) - v) p → 0`).
  have hv_zero : ∀ᵐ x ∂volume, x ∉ Ω → v x = 0 := by
    have heq_0 : eLpNorm v p (volume.restrict Ωᶜ) = 0 :=
      le_antisymm (ge_of_tendsto hconv (Eventually.of_forall fun k ↦ by
        have : eLpNorm v p (volume.restrict Ωᶜ) =
            eLpNorm (fun x ↦ u (σ k) x - v x) p (volume.restrict Ωᶜ) := by
          rw [← eLpNorm_neg]
          refine eLpNorm_congr_ae ?_
          filter_upwards [(ae_restrict_iff' hΩ.compl).mpr (Eventually.of_forall fun x hx ↦
            hsupp (σ k) x hx)] with x hx
          simp [hx]
        rw [this]; exact eLpNorm_mono_measure _ Measure.restrict_le_self)) bot_le
    have hae := (eLpNorm_eq_zero_iff (lt_of_lt_of_le zero_lt_one hp1).ne').mp heq_0
    exact (ae_restrict_iff' hΩ.compl).mp hae
  exact ⟨v, σ, hv_mem, hv_zero, hσ_mono, hconv⟩

/-- **Subcritical Rellich–Kondrachov `W^{1,p}_0(Ω) ↪↪ L^q(Ω)` for `p ≤ q < p*`**
(via Hölder interpolation between strong `L^p` convergence and a uniform `L^{p*}` bound,
Evans §5.7 Theorem 1 / Brezis Theorem 9.16).
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 5.7, Theorem 1 (Rellich–Kondrachov)" (relation := adapted)]
theorem rellich_kondrachov_w1p_lq_of_lpstar {d : ℕ} {p q r : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hptop : p ≠ ⊤) (hpq : p ≤ q) (hqr : q < r) (hrtop : r ≠ ⊤)
    {Ω : Set (Fin d → ℝ)} (hΩ : MeasurableSet Ω) {R M : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M)
    (hΩ_bdd : Ω ⊆ Metric.closedBall (0 : Fin d → ℝ) R)
    {u : ℕ → (Fin d → ℝ) → ℝ} {g : ℕ → Fin d → (Fin d → ℝ) → ℝ}
    (hu_mem : ∀ n, MemLp (u n) p volume)
    (hu_r : ∀ n, MemLp (u n) r volume)
    (hg_mem : ∀ n i, MemLp (g n i) p volume)
    (hweak : ∀ n i, HasWeakPartialR i (u n) (g n i))
    (hsupp : ∀ n x, x ∉ Ω → u n x = 0)
    (hbdd_u : ∀ n, eLpNorm (u n) p volume ≤ ENNReal.ofReal M)
    (hbdd_r : ∀ n, eLpNorm (u n) r volume ≤ ENNReal.ofReal M)
    (hbdd_g : ∀ n, ∑ i : Fin d, eLpNorm (g n i) p volume ≤ ENNReal.ofReal M) :
    ∃ (v : (Fin d → ℝ) → ℝ) (σ : ℕ → ℕ),
      MemLp v q volume ∧ (∀ᵐ x ∂volume, x ∉ Ω → v x = 0) ∧ StrictMono σ ∧
      Tendsto (fun k ↦ eLpNorm (fun x ↦ u (σ k) x - v x) q volume) atTop (𝓝 0) := by
  obtain ⟨v, σ, hv_p, hv_zero, hσ_mono, hconv_p⟩ :=
    rellich_kondrachov_w1p_lp hp1 hptop hΩ hR hM hΩ_bdd hu_mem hg_mem hweak hsupp hbdd_u hbdd_g
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one hp1).ne' hptop
  have hqtop : q ≠ ⊤ := (lt_of_lt_of_le hqr le_top).ne
  have hq_pos : 0 < q.toReal :=
    ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one (hp1.trans hpq)).ne' hqtop
  have hr_pos : 0 < r.toReal :=
    ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one ((hp1.trans hpq).trans hqr.le)).ne' hrtop
  have hpq_r : p.toReal ≤ q.toReal := ENNReal.toReal_mono hqtop hpq
  have hqr_r : q.toReal < r.toReal := ENNReal.toReal_strict_mono hrtop hqr
  -- Extract a.e. convergent subsequence (to get `eLpNorm v r ≤ M` by Fatou).
  have hnorm_v_r : eLpNorm v r volume ≤ ENNReal.ofReal M := by
    have htm : TendstoInMeasure volume (fun k ↦ u (σ k)) atTop v :=
      MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm_of_ne_top
        (lt_of_lt_of_le zero_lt_one hp1).ne' hptop
        (by simpa [Pi.sub_def] using hconv_p)
    obtain ⟨τ, _, hae⟩ := htm.exists_seq_tendsto_ae
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal
      (lt_of_lt_of_le zero_lt_one ((hp1.trans hpq).trans hqr.le)).ne' hrtop
      hv_p.aestronglyMeasurable]
    have hfatou : ∫⁻ x, ‖v x‖ₑ ^ r.toReal ≤
        liminf (fun k ↦ ∫⁻ x, ‖u (σ (τ k)) x‖ₑ ^ r.toReal) atTop := by
      have hcon : (fun x ↦ ‖v x‖ₑ ^ r.toReal) =ᵐ[volume]
          fun x ↦ liminf (fun k ↦ ‖u (σ (τ k)) x‖ₑ ^ r.toReal) atTop := by
        filter_upwards [hae] with x hx
        exact ((ENNReal.continuous_rpow_const (y := r.toReal)).tendsto _
          |>.comp hx.enorm).liminf_eq.symm
      rw [lintegral_congr_ae hcon]
      exact lintegral_liminf_le' fun k ↦
        (hu_r (σ (τ k))).aestronglyMeasurable.enorm.pow_const r.toReal
    have hlim : liminf (fun k ↦ ∫⁻ x, ‖u (σ (τ k)) x‖ₑ ^ r.toReal) atTop ≤
        ENNReal.ofReal M ^ r.toReal :=
      liminf_le_of_frequently_le' (Eventually.of_forall fun k ↦ by
        have h := hbdd_r (σ (τ k))
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal
          (lt_of_lt_of_le zero_lt_one ((hp1.trans hpq).trans hqr.le)).ne' hrtop
          (hu_r (σ (τ k))).aestronglyMeasurable] at h
        have hp' := ENNReal.rpow_le_rpow h hr_pos.le
        rwa [← ENNReal.rpow_mul, one_div_mul_cancel hr_pos.ne', ENNReal.rpow_one] at hp').frequently
    have hp' := ENNReal.rpow_le_rpow (hfatou.trans hlim) (by positivity : 0 ≤ 1 / r.toReal)
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel hr_pos.ne', ENNReal.rpow_one] at hp'
  have hv_r : MemLp v r volume := lt_of_le_of_lt hnorm_v_r ENNReal.ofReal_lt_top
  -- Hölder interpolation: `‖f‖_q ≤ ‖f‖_p^θ * ‖f‖_r^(1 - θ)` with `1/q = θ/p + (1-θ)/r`.
  have hinterp : ∀ f : (Fin d → ℝ) → ℝ, MemLp f p volume → MemLp f r volume →
      let θ : ℝ := p.toReal * (r.toReal - q.toReal) / (q.toReal * (r.toReal - p.toReal))
      eLpNorm f q volume ≤ eLpNorm f p volume ^ θ * eLpNorm f r volume ^ (1 - θ) := by
    intro f hf_p hf_r θ
    by_cases hpq_eq : q = p
    · subst hpq_eq
      have hθ1 : θ = 1 := by
        dsimp [θ]
        exact div_self (mul_ne_zero hq_pos.ne' (sub_ne_zero.mpr hqr_r.ne'))
      rw [hθ1, sub_self, ENNReal.rpow_one, ENNReal.rpow_zero, mul_one]
    · have hpq_lt : p.toReal < q.toReal :=
        lt_of_le_of_ne hpq_r fun heq ↦
          hpq_eq ((ENNReal.toReal_eq_toReal_iff' hqtop hptop).mp heq.symm)
      have hθ_pos : 0 < θ := by
        dsimp [θ]; exact div_pos (mul_pos hp_pos (by linarith)) (mul_pos hq_pos (by linarith))
      have h1θ_eq : 1 - θ =
          r.toReal * (q.toReal - p.toReal) / (q.toReal * (r.toReal - p.toReal)) := by
        dsimp [θ]; field_simp [hq_pos.ne', (show r.toReal - p.toReal ≠ 0 by linarith)]; ring
      have h1θ_pos : 0 < 1 - θ := by
        rw [h1θ_eq]; exact div_pos (mul_pos hr_pos (by linarith)) (mul_pos hq_pos (by linarith))
      set α : ℝ := p.toReal / (q.toReal * θ)
      set β : ℝ := r.toReal / (q.toReal * (1 - θ))
      have hα_eq : α = (r.toReal - p.toReal) / (r.toReal - q.toReal) := by
        dsimp [α, θ]; field_simp [hp_pos.ne', hq_pos.ne',
          (show r.toReal - p.toReal ≠ 0 by linarith),
          (show r.toReal - q.toReal ≠ 0 by linarith)]
      have hβ_eq : β = (r.toReal - p.toReal) / (q.toReal - p.toReal) := by
        dsimp [β]; rw [h1θ_eq]
        field_simp [hr_pos.ne', hq_pos.ne', (show r.toReal - p.toReal ≠ 0 by linarith),
          (show q.toReal - p.toReal ≠ 0 by linarith)]
      have hconj : Real.HolderConjugate α β := by
        refine Real.holderConjugate_iff.mpr ⟨?_, ?_⟩
        · rw [hα_eq, one_lt_div (by linarith)]; linarith
        · rw [hα_eq, hβ_eq]
          field_simp [show r.toReal - p.toReal ≠ 0 by linarith]; ring
      have hlin := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj
        (f := fun x ↦ ‖f x‖ₑ ^ (q.toReal * θ))
        (g := fun x ↦ ‖f x‖ₑ ^ (q.toReal * (1 - θ)))
        (hf_p.aestronglyMeasurable.enorm.pow_const _)
        (hf_r.aestronglyMeasurable.enorm.pow_const _)
      have hL : ∫⁻ x, ‖f x‖ₑ ^ q.toReal =
          ∫⁻ x, ‖f x‖ₑ ^ (q.toReal * θ) * ‖f x‖ₑ ^ (q.toReal * (1 - θ)) :=
        lintegral_congr fun x ↦ by
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]; congr 1; ring
      have hR1 : (∫⁻ x, (‖f x‖ₑ ^ (q.toReal * θ)) ^ α) ^ (1 / α) =
          (∫⁻ x, ‖f x‖ₑ ^ p.toReal) ^ (q.toReal * θ / p.toReal) := by
        have h1 : ∀ x, (‖f x‖ₑ ^ (q.toReal * θ)) ^ α = ‖f x‖ₑ ^ p.toReal := fun x ↦ by
          rw [← ENNReal.rpow_mul]; congr 1; dsimp [α]
          field_simp [hq_pos.ne', hθ_pos.ne']
        simp_rw [h1]; congr 1; dsimp [α]; field_simp [hp_pos.ne']
      have hR2 : (∫⁻ x, (‖f x‖ₑ ^ (q.toReal * (1 - θ))) ^ β) ^ (1 / β) =
          (∫⁻ x, ‖f x‖ₑ ^ r.toReal) ^ (q.toReal * (1 - θ) / r.toReal) := by
        have h1 : ∀ x, (‖f x‖ₑ ^ (q.toReal * (1 - θ))) ^ β = ‖f x‖ₑ ^ r.toReal := fun x ↦ by
          rw [← ENNReal.rpow_mul]; congr 1; dsimp [β]
          field_simp [hq_pos.ne', h1θ_pos.ne']
        simp_rw [h1]; congr 1; dsimp [β]; field_simp [hr_pos.ne']
      change ∫⁻ a, ‖f a‖ₑ ^ (q.toReal * θ) * ‖f a‖ₑ ^ (q.toReal * (1 - θ)) ≤ _ at hlin
      rw [← hL, hR1, hR2] at hlin
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (lt_of_lt_of_le zero_lt_one (hp1.trans hpq)).ne'
            hqtop hf_p.aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_enorm_toReal (lt_of_lt_of_le zero_lt_one hp1).ne' hptop
            hf_p.aestronglyMeasurable,
        eLpNorm_eq_lintegral_rpow_enorm_toReal
          (lt_of_lt_of_le zero_lt_one ((hp1.trans hpq).trans hqr.le)).ne' hrtop
            hf_r.aestronglyMeasurable]
      have hp' := ENNReal.rpow_le_rpow hlin (by positivity : 0 ≤ 1 / q.toReal)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ← ENNReal.rpow_mul, ← ENNReal.rpow_mul] at hp'
      refine hp'.trans_eq ?_
      rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      congr 2 <;> field_simp [hq_pos.ne']
  set θ : ℝ := p.toReal * (r.toReal - q.toReal) / (q.toReal * (r.toReal - p.toReal))
  have hθ_pos : 0 < θ := by
    dsimp [θ]; exact div_pos (mul_pos hp_pos (by linarith)) (mul_pos hq_pos (by linarith))
  have h1θ_nn : 0 ≤ 1 - θ := by
    have : 1 - θ = r.toReal * (q.toReal - p.toReal) / (q.toReal * (r.toReal - p.toReal)) := by
      dsimp [θ]; field_simp [hq_pos.ne', (show r.toReal - p.toReal ≠ 0 by linarith)]; ring
    rw [this]
    exact div_nonneg (mul_nonneg hr_pos.le (by linarith)) (mul_nonneg hq_pos.le (by linarith))
  have hv_q : MemLp v q volume := by
    exact lt_of_le_of_lt (hinterp v hv_p hv_r)
      (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hθ_pos.le hv_p.eLpNorm_lt_top.ne)
        (ENNReal.rpow_lt_top_of_nonneg h1θ_nn hv_r.eLpNorm_lt_top.ne))
  have hconv_q : Tendsto (fun k ↦ eLpNorm (fun x ↦ u (σ k) x - v x) q volume) atTop (𝓝 0) := by
    have hdom_t : Tendsto (fun k ↦
        eLpNorm (fun x ↦ u (σ k) x - v x) p volume ^ θ *
          (2 * ENNReal.ofReal M) ^ (1 - θ)) atTop (𝓝 0) := by
      have ht := (ENNReal.continuous_rpow_const (y := θ)).tendsto 0 |>.comp hconv_p
      rw [ENNReal.zero_rpow_of_pos hθ_pos] at ht
      simpa using ENNReal.Tendsto.mul_const ht (Or.inr
        (ENNReal.rpow_ne_top_of_nonneg h1θ_nn
          (ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdom_t
      (fun _ ↦ bot_le) (fun k ↦ ?_)
    have hsub_r : eLpNorm (fun x ↦ u (σ k) x - v x) r volume ≤ 2 * ENNReal.ofReal M := by
      have h1 : eLpNorm (u (σ k) - v) r volume ≤ eLpNorm (u (σ k)) r volume + eLpNorm v r volume :=
        eLpNorm_sub_le ((hp1.trans hpq).trans hqr.le)
      calc eLpNorm (fun x ↦ u (σ k) x - v x) r volume
          ≤ eLpNorm (u (σ k)) r volume + eLpNorm v r volume := h1
        _ ≤ ENNReal.ofReal M + ENNReal.ofReal M := add_le_add (hbdd_r (σ k)) hnorm_v_r
        _ = 2 * ENNReal.ofReal M := (two_mul _).symm
    exact (hinterp (fun x ↦ u (σ k) x - v x) ((hu_mem (σ k)).sub hv_p)
      ((hu_r (σ k)).sub hv_r)).trans (by gcongr)
  exact ⟨v, σ, hv_q, hv_zero, hσ_mono, hconv_q⟩

end GeometricRellichKondrachov

end OptimizationDynamics.PDE.Elliptic.RellichKondrachovBox
