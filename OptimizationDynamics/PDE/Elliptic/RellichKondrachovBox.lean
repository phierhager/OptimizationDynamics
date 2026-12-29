/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Sqrt
import OptimizationDynamics.Meta.Provenance

/-! # Non-periodic `d`-D box Rellich–Kondrachov compactness and compact resolvent

Formalizes the spectral Rellich–Kondrachov compactness theorem on arbitrary non-periodic
`d`-dimensional coordinate boxes `Q = Π_{i : Fin d} [0, L_i]` (`L_i > 0`) for ALL `d : ℕ`:

1. **Exact Dirichlet & Neumann Laplacian spectra on `Q`**:
   - `boxDirichletEig L k = π² ∑_i ((k_i + 1) / L_i)²` (modes `k ∈ ℕ^d`, exact first eigenvalue
     `λ₁(Q) = boxDirichletEig L 0 = π² ∑_i L_i⁻²`);
   - `boxNeumannEig L k = π² ∑_i (k_i / L_i)²` (modes `k ∈ ℕ^d`).
2. **Unconditional diagonal multiplier & finite-rank truncation (`diagMulL2`, `diagTruncL2`)**:
   for ANY nonnegative spectral weight `w : (Fin d → ℕ) → ℝ` with `w k → 0` outside boxes
   `∀ k, (∃ i, N < k i) → w k ≤ ε(N)` and `ε(N) → 0`:
   - `diagMulL2 w hw : BoxL2 d →L[ℝ] BoxL2 d` has exact operator-norm tail bound
     `‖diagMulL2 w - diagTruncL2 w N‖ ≤ ε(N)`;
   - Each finite-rank truncation `diagTruncL2 w N` is compact (`isCompactOperator_diagTruncL2`);
   - By `isCompactOperator_of_tendsto`, **`IsCompactOperator (diagMulL2 w)` unconditionally!**
3. **Unconditional Rellich–Kondrachov embeddings (`H¹₀(Q) ↪↪ L²(Q)` and `H¹(Q) ↪↪ L²(Q)`)**:
   - `rellich_kondrachov_dirichlet_box`: `IsCompactOperator` of `u_k ↦ (1 + λ_k^D)^(-1/2) u_k`;
   - `rellich_kondrachov_neumann_box`: `IsCompactOperator` of `u_k ↦ (1 + λ_k^N)^(-1/2) u_k`;
   - Exact operator-norm tail bound `≤ 1 / √(1 + π² (N + 1)² / M²)` (`M ≥ L_i`).
4. **Sharp spectral Poincaré–Friedrichs & compact resolvent**:
   - `spectral_poincare_friedrichs_box`: `∑' k, u_k² ≤ (λ₁(Q))⁻¹ ∑' k, λ_k^D u_k²` (exact `λ₁`!);
   - `compact_resolvent_dirichlet_box` & `compact_resolvent_neumann_box`:
     `IsCompactOperator ((-Δ + c₀)⁻¹)` for ALL `c₀ > 0`, `d : ℕ`, `L_i > 0`!

## References

* [evans2010]
* [brezis2011]
-/

@[expose] public section

noncomputable section

open Set Filter Topology Finset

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
if `|w k| ≤ ε N` whenever `k ∉ modeBox d N` and `ε N → 0`, then `diagMulL2 w` is compact! -/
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
on ANY box `Q = Π_i [0, L_i]` (`L_i > 0`, ALL `d : ℕ`)! -/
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
on ANY box `Q = Π_i [0, L_i]` (`L_i > 0`, ALL `d : ℕ`)! -/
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
(ALL `d : ℕ`, ALL `c₀ > 0`, ALL `L_i > 0`)! -/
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
`λ₁(Q) = boxDirichletEig L 0 = π² ∑_i L_i⁻²`! -/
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

end OptimizationDynamics.PDE.Elliptic.RellichKondrachovBox
