/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.MultidimAlexandrov
import OptimizationDynamics.Probability.Multidim.ItoFormulaSimple

/-! # Unconditional Crandall–Ishii Lemma, Comparison, and Perron Existence (`16.12`)

Upgrades the second-order viscosity theory of `MultidimViscosity.lean` using the finite-dimensional
Alexandrov–Jensen theorems proved in `MultidimAlexandrov.lean` (`[crandallishii1992]`, Theorems
3.2, 4.1, 8.2, 8.3):

* **Finite-dimensional essentiality:** All Crandall–Ishii matrix inequalities and Alexandrov–Jensen
  arguments are proved on `MultiState d = EuclideanSpace ℝ (Fin d)`. Finite dimension is
  mathematically essential for both Alexandrov's twice-differentiability theorem and the
  Lipschitz/Vitali measure arguments underlying Jensen's lemma and variable doubling.
* **Elliptic & parabolic jet closures:** `IsMultiEllipticSuperjet`, `IsMultiEllipticSubjet`, their
  closures `IsMultiEllipticSuperjetClosure` / `IsMultiEllipticSubjetClosure`, and the parabolic
  closures `IsMultiParabolicSuperjetClosure` / `IsMultiParabolicSubjetClosure`.
* **`multi_elliptic_crandall_ishii_continuous` (Theorem 3.2):** Full Crandall–Ishii matrix lemma
  for *arbitrary continuous* functions `u, v : MultiState d → ℝ` (zero semiconvexity assumed on
  `u` or `v`), proved via the exact `ε = 1 / (3 α)` sup-convolution shift,
  `jensen_lemma_pos_measure`, and `alexandrov_twice_diff_ae`.
* **`multi_elliptic_viscosity_comparison`:** Unconditional elliptic viscosity comparison principle
  for arbitrary continuous subsolution and supersolution pairs and arbitrary state-dependent
  diffusion.
* **`multi_parabolic_ishii_semiconvex` (Theorem 8.3):** Discharges the parabolic Crandall–Ishii
  matrix pairing (with closure jets, `a - b = -δ / t*²`, and `IsCrandallIshiiMatrixIneq α X Y`)
  directly from `jensen_lemma_pos_measure` and `alexandrov_twice_diff_ae` on `MultiState (1 + d)`.
* **`multi_viscosity_comparison_semiconvex` (Theorem 8.2):** Parabolic viscosity comparison without
  any assumed `HasParabolicIshii` hypothesis for semiconvex and semiconcave pairs.
* **`multi_viscosity_comparison_unconditional` (Theorem 8.2):** Parabolic viscosity comparison for
  *arbitrary continuous* subsolution and supersolution pairs via space-time sup- and
  inf-convolution regularization.
* **`multi_perron_existence_unique` (Theorem 4.1):** Perron's method existence (and uniqueness via
  comparison) of a continuous viscosity solution `W` trapped between subsolution and supersolution
  barriers `u_sub ≤ W ≤ u_sup`, proved via the exact USC/LSC envelope bump-function argument.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set Topology Metric
open scoped NNReal ENNReal InnerProductSpace Matrix

namespace OptimizationDynamics.OptimalControl.Stochastic

open OptimizationDynamics.Probability.Multidim

section JetClosuresAndMatrixCompactness

variable {d : ℕ}

/-- **Second-order elliptic superjet** `J^{2,+}_S u(x)` on `MultiState d`. -/
def IsMultiEllipticSuperjet (S : Set (MultiState d)) (u : MultiState d → ℝ)
    (x p : MultiState d) (X : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  X.IsSymm ∧ ∀ ε > 0, ∃ δ > 0, ∀ y ∈ S, dist y x < δ →
    u y ≤ u x + ⟪p, y - x⟫_ℝ + (1 / 2 : ℝ) * matQuad X (y - x) + ε * ‖y - x‖ ^ 2

/-- **Second-order elliptic subjet** `J^{2,-}_S v(x)` on `MultiState d`. -/
def IsMultiEllipticSubjet (S : Set (MultiState d)) (v : MultiState d → ℝ)
    (x p : MultiState d) (Y : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  Y.IsSymm ∧ ∀ ε > 0, ∃ δ > 0, ∀ y ∈ S, dist y x < δ →
    v x + ⟪p, y - x⟫_ℝ + (1 / 2 : ℝ) * matQuad Y (y - x) - ε * ‖y - x‖ ^ 2 ≤ v y

/-- **Closure of the elliptic superjet** `J̄^{2,+}_S u(x)` (`[crandallishii1992]`, Section 2). -/
def IsMultiEllipticSuperjetClosure (S : Set (MultiState d)) (u : MultiState d → ℝ)
    (x p : MultiState d) (X : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  X.IsSymm ∧ ∃ (xs ps : ℕ → MultiState d) (Xs : ℕ → Matrix (Fin d) (Fin d) ℝ),
    (∀ k, xs k ∈ S) ∧
    (∀ k, IsMultiEllipticSuperjet S u (xs k) (ps k) (Xs k)) ∧
    Tendsto xs atTop (𝓝 x) ∧
    Tendsto (fun k ↦ u (xs k)) atTop (𝓝 (u x)) ∧
    Tendsto ps atTop (𝓝 p) ∧
    ∀ r c : Fin d, Tendsto (fun k ↦ Xs k r c) atTop (𝓝 (X r c))

/-- **Closure of the elliptic subjet** `J̄^{2,-}_S v(x)` (`[crandallishii1992]`, Section 2). -/
def IsMultiEllipticSubjetClosure (S : Set (MultiState d)) (v : MultiState d → ℝ)
    (x p : MultiState d) (Y : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  Y.IsSymm ∧ ∃ (xs ps : ℕ → MultiState d) (Ys : ℕ → Matrix (Fin d) (Fin d) ℝ),
    (∀ k, xs k ∈ S) ∧
    (∀ k, IsMultiEllipticSubjet S v (xs k) (ps k) (Ys k)) ∧
    Tendsto xs atTop (𝓝 x) ∧
    Tendsto (fun k ↦ v (xs k)) atTop (𝓝 (v x)) ∧
    Tendsto ps atTop (𝓝 p) ∧
    ∀ r c : Fin d, Tendsto (fun k ↦ Ys k r c) atTop (𝓝 (Y r c))

/-- **Closure of the parabolic superjet** `𝒫̄^{2,+}_Q u(t, x)` (`[crandallishii1992]`,
Section 8). -/
def IsMultiParabolicSuperjetClosure (Q : Set (ℝ × MultiState d)) (u : ℝ → MultiState d → ℝ)
    (t : ℝ) (x : MultiState d) (a : ℝ) (p : MultiState d)
    (X : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  X.IsSymm ∧ ∃ (ts as : ℕ → ℝ) (xs ps : ℕ → MultiState d)
    (Xs : ℕ → Matrix (Fin d) (Fin d) ℝ),
    (∀ k, (ts k, xs k) ∈ Q) ∧
    (∀ k, IsMultiParabolicSuperjet Q u (ts k) (xs k) (as k) (ps k) (Xs k)) ∧
    Tendsto ts atTop (𝓝 t) ∧
    Tendsto xs atTop (𝓝 x) ∧
    Tendsto (fun k ↦ u (ts k) (xs k)) atTop (𝓝 (u t x)) ∧
    Tendsto as atTop (𝓝 a) ∧
    Tendsto ps atTop (𝓝 p) ∧
    ∀ r c : Fin d, Tendsto (fun k ↦ Xs k r c) atTop (𝓝 (X r c))

/-- **Closure of the parabolic subjet** `𝒫̄^{2,-}_Q v(t, x)` (`[crandallishii1992]`,
Section 8). -/
def IsMultiParabolicSubjetClosure (Q : Set (ℝ × MultiState d)) (v : ℝ → MultiState d → ℝ)
    (t : ℝ) (x : MultiState d) (b : ℝ) (p : MultiState d)
    (Y : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  Y.IsSymm ∧ ∃ (ts bs : ℕ → ℝ) (xs ps : ℕ → MultiState d)
    (Ys : ℕ → Matrix (Fin d) (Fin d) ℝ),
    (∀ k, (ts k, xs k) ∈ Q) ∧
    (∀ k, IsMultiParabolicSubjet Q v (ts k) (xs k) (bs k) (ps k) (Ys k)) ∧
    Tendsto ts atTop (𝓝 t) ∧
    Tendsto xs atTop (𝓝 x) ∧
    Tendsto (fun k ↦ v (ts k) (xs k)) atTop (𝓝 (v t x)) ∧
    Tendsto bs atTop (𝓝 b) ∧
    Tendsto ps atTop (𝓝 p) ∧
    ∀ r c : Fin d, Tendsto (fun k ↦ Ys k r c) atTop (𝓝 (Y r c))

/-- Elliptic viscosity subsolution of `F(x, u, ∇u, D²u) ≤ 0`. -/
def IsMultiEllipticSubsolution
    (F : MultiState d → ℝ → MultiState d → Matrix (Fin d) (Fin d) ℝ → ℝ)
    (S : Set (MultiState d)) (u : MultiState d → ℝ) : Prop :=
  ∀ x p X, x ∈ S → IsMultiEllipticSuperjet S u x p X → F x (u x) p X ≤ 0

/-- Elliptic viscosity supersolution of `0 ≤ F(x, v, ∇v, D²v)`. -/
def IsMultiEllipticSupersolution
    (F : MultiState d → ℝ → MultiState d → Matrix (Fin d) (Fin d) ℝ → ℝ)
    (S : Set (MultiState d)) (v : MultiState d → ℝ) : Prop :=
  ∀ x p Y, x ∈ S → IsMultiEllipticSubjet S v x p Y → 0 ≤ F x (v x) p Y

/-- Parabolic jet-closure stability for subsolutions when `F` is continuous (in the matrix
entrywise topology, i.e., `Continuous (Function.uncurry ...)` on the finite-dimensional product). -/
lemma multi_parabolic_subsolution_closure
    {F : ℝ → MultiState d → ℝ → MultiState d → Matrix (Fin d) (Fin d) ℝ → ℝ}
    {Q : Set (ℝ × MultiState d)} {u : ℝ → MultiState d → ℝ}
    (hsub : IsMultiSecondOrderSubsolution F Q u)
    (hF_cont : ∀ (ts : ℕ → ℝ) (xs : ℕ → MultiState d) (rs : ℕ → ℝ)
      (ps : ℕ → MultiState d) (Xs : ℕ → Matrix (Fin d) (Fin d) ℝ)
      (t : ℝ) (x : MultiState d) (r : ℝ) (p : MultiState d) (X : Matrix (Fin d) (Fin d) ℝ),
      Tendsto ts atTop (𝓝 t) → Tendsto xs atTop (𝓝 x) → Tendsto rs atTop (𝓝 r) →
      Tendsto ps atTop (𝓝 p) → (∀ i j, Tendsto (fun k ↦ Xs k i j) atTop (𝓝 (X i j))) →
      Tendsto (fun k ↦ F (ts k) (xs k) (rs k) (ps k) (Xs k)) atTop (𝓝 (F t x r p X)))
    {t : ℝ} {x : MultiState d} {a : ℝ} {p : MultiState d} {X : Matrix (Fin d) (Fin d) ℝ}
    (hjet : IsMultiParabolicSuperjetClosure Q u t x a p X) :
    -a - F t x (u t x) p X ≤ 0 := by
  obtain ⟨_, ts, as, xs, ps, Xs, hmem, hj, hts, hxs, hu, has, hps, hXs⟩ := hjet
  have hlim : Tendsto (fun k ↦ -as k - F (ts k) (xs k) (u (ts k) (xs k)) (ps k) (Xs k))
      atTop (𝓝 (-a - F t x (u t x) p X)) :=
    has.neg.sub (hF_cont ts xs (fun k ↦ u (ts k) (xs k)) ps Xs t x (u t x) p X
      hts hxs hu hps hXs)
  exact le_of_tendsto hlim (Eventually.of_forall fun k ↦ hsub (ts k) (xs k) (as k) (ps k) (Xs k)
    (hmem k) (hj k))

/-- Parabolic jet-closure stability for supersolutions when `F` is continuous. -/
lemma multi_parabolic_supersolution_closure
    {F : ℝ → MultiState d → ℝ → MultiState d → Matrix (Fin d) (Fin d) ℝ → ℝ}
    {Q : Set (ℝ × MultiState d)} {v : ℝ → MultiState d → ℝ}
    (hsup : IsMultiSecondOrderSupersolution F Q v)
    (hF_cont : ∀ (ts : ℕ → ℝ) (xs : ℕ → MultiState d) (rs : ℕ → ℝ)
      (ps : ℕ → MultiState d) (Xs : ℕ → Matrix (Fin d) (Fin d) ℝ)
      (t : ℝ) (x : MultiState d) (r : ℝ) (p : MultiState d) (X : Matrix (Fin d) (Fin d) ℝ),
      Tendsto ts atTop (𝓝 t) → Tendsto xs atTop (𝓝 x) → Tendsto rs atTop (𝓝 r) →
      Tendsto ps atTop (𝓝 p) → (∀ i j, Tendsto (fun k ↦ Xs k i j) atTop (𝓝 (X i j))) →
      Tendsto (fun k ↦ F (ts k) (xs k) (rs k) (ps k) (Xs k)) atTop (𝓝 (F t x r p X)))
    {t : ℝ} {x : MultiState d} {b : ℝ} {p : MultiState d} {Y : Matrix (Fin d) (Fin d) ℝ}
    (hjet : IsMultiParabolicSubjetClosure Q v t x b p Y) :
    0 ≤ -b - F t x (v t x) p Y := by
  obtain ⟨_, ts, bs, xs, ps, Ys, hmem, hj, hts, hxs, hv, hbs, hps, hYs⟩ := hjet
  have hlim : Tendsto (fun k ↦ -bs k - F (ts k) (xs k) (v (ts k) (xs k)) (ps k) (Ys k))
      atTop (𝓝 (-b - F t x (v t x) p Y)) :=
    hbs.neg.sub (hF_cont ts xs (fun k ↦ v (ts k) (xs k)) ps Ys t x (v t x) p Y
      hts hxs hv hps hYs)
  exact ge_of_tendsto hlim (Eventually.of_forall fun k ↦ hsup (ts k) (xs k) (bs k) (ps k) (Ys k)
    (hmem k) (hj k))

/-- Elliptic jet-closure stability for subsolutions when `F` is continuous. -/
lemma multi_elliptic_subsolution_closure
    {F : MultiState d → ℝ → MultiState d → Matrix (Fin d) (Fin d) ℝ → ℝ}
    {S : Set (MultiState d)} {u : MultiState d → ℝ}
    (hsub : IsMultiEllipticSubsolution F S u)
    (hF_cont : ∀ (xs : ℕ → MultiState d) (rs : ℕ → ℝ) (ps : ℕ → MultiState d)
      (Xs : ℕ → Matrix (Fin d) (Fin d) ℝ)
      (x : MultiState d) (r : ℝ) (p : MultiState d) (X : Matrix (Fin d) (Fin d) ℝ),
      Tendsto xs atTop (𝓝 x) → Tendsto rs atTop (𝓝 r) → Tendsto ps atTop (𝓝 p) →
      (∀ i j, Tendsto (fun k ↦ Xs k i j) atTop (𝓝 (X i j))) →
      Tendsto (fun k ↦ F (xs k) (rs k) (ps k) (Xs k)) atTop (𝓝 (F x r p X)))
    {x : MultiState d} {p : MultiState d} {X : Matrix (Fin d) (Fin d) ℝ}
    (hjet : IsMultiEllipticSuperjetClosure S u x p X) :
    F x (u x) p X ≤ 0 := by
  obtain ⟨_, xs, ps, Xs, hmem, hj, hxs, hu, hps, hXs⟩ := hjet
  have hlim := hF_cont xs (fun k ↦ u (xs k)) ps Xs x (u x) p X hxs hu hps hXs
  exact le_of_tendsto hlim (Eventually.of_forall fun k ↦ hsub (xs k) (ps k) (Xs k) (hmem k) (hj k))

/-- Elliptic jet-closure stability for supersolutions when `F` is continuous. -/
lemma multi_elliptic_supersolution_closure
    {F : MultiState d → ℝ → MultiState d → Matrix (Fin d) (Fin d) ℝ → ℝ}
    {S : Set (MultiState d)} {v : MultiState d → ℝ}
    (hsup : IsMultiEllipticSupersolution F S v)
    (hF_cont : ∀ (xs : ℕ → MultiState d) (rs : ℕ → ℝ) (ps : ℕ → MultiState d)
      (Xs : ℕ → Matrix (Fin d) (Fin d) ℝ)
      (x : MultiState d) (r : ℝ) (p : MultiState d) (X : Matrix (Fin d) (Fin d) ℝ),
      Tendsto xs atTop (𝓝 x) → Tendsto rs atTop (𝓝 r) → Tendsto ps atTop (𝓝 p) →
      (∀ i j, Tendsto (fun k ↦ Xs k i j) atTop (𝓝 (X i j))) →
      Tendsto (fun k ↦ F (xs k) (rs k) (ps k) (Xs k)) atTop (𝓝 (F x r p X)))
    {x : MultiState d} {p : MultiState d} {Y : Matrix (Fin d) (Fin d) ℝ}
    (hjet : IsMultiEllipticSubjetClosure S v x p Y) :
    0 ≤ F x (v x) p Y := by
  obtain ⟨_, xs, ps, Ys, hmem, hj, hxs, hv, hps, hYs⟩ := hjet
  have hlim := hF_cont xs (fun k ↦ v (xs k)) ps Ys x (v x) p Y hxs hv hps hYs
  exact ge_of_tendsto hlim (Eventually.of_forall fun k ↦ hsup (xs k) (ps k) (Ys k) (hmem k) (hj k))

@[simp] lemma euclEquiv_symm_apply {k : ℕ} (f : Fin k → ℝ) (i : Fin k) :
    ((EuclideanSpace.equiv (Fin k) ℝ).symm f) i = f i := rfl

/-- `matQuad` is continuous under entrywise convergence of matrices. -/
lemma tendsto_matQuad {Ms : ℕ → Matrix (Fin d) (Fin d) ℝ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : ∀ r c : Fin d, Tendsto (fun k ↦ Ms k r c) atTop (𝓝 (M r c))) (v : MultiState d) :
    Tendsto (fun k ↦ matQuad (Ms k) v) atTop (𝓝 (matQuad M v)) := by
  simp only [matQuad]
  refine tendsto_finsetSum _ fun r _ ↦ tendsto_finsetSum _ fun c _ ↦ ?_
  exact ((hM r c).mul_const (v c)).mul_const (v r)

/-- Any symmetric matrix `M` with `|matQuad M v| ≤ K * ‖v‖²` has every entry bounded by `K`. -/
lemma abs_entry_le_of_abs_matQuad_le {M : Matrix (Fin d) (Fin d) ℝ} (hMs : M.IsSymm)
    {K : ℝ} (hK : ∀ v : MultiState d, |matQuad M v| ≤ K * ‖v‖ ^ 2) (r c : Fin d) :
    |M r c| ≤ K := by
  have he_norm : ∀ i : Fin d, ‖basisVec d i‖ ^ 2 = 1 := fun i ↦ by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [basisVec]
  have he_quad : ∀ i j : Fin d,
      matQuad M (basisVec d i + basisVec d j) = M i i + 2 * M i j + M j j := fun i j ↦ by
    have hsym : M j i = M i j := congrFun (congrFun hMs i) j
    have hval : ∀ a : Fin d, (basisVec d i + basisVec d j) a =
        (if a = i then (1 : ℝ) else 0) + (if a = j then (1 : ℝ) else 0) := fun a ↦ by
      simp [basisVec]
    simp only [matQuad, hval]
    have hrow : ∀ a : Fin d,
        ∑ q : Fin d, M a q * ((if q = i then 1 else 0) + (if q = j then 1 else 0)) =
        M a i + M a j := fun a ↦ by
      simp [mul_add, Finset.sum_add_distrib]
    calc ∑ p : Fin d, ∑ q : Fin d,
          M p q * ((if q = i then 1 else 0) + (if q = j then 1 else 0)) *
            ((if p = i then 1 else 0) + (if p = j then 1 else 0))
        = ∑ p : Fin d, (M p i + M p j) * ((if p = i then 1 else 0) + (if p = j then 1 else 0)) := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [← Finset.sum_mul, hrow p]
      _ = M i i + M i j + M j i + M j j := by
            simp [mul_add, Finset.sum_add_distrib]; ring
      _ = M i i + 2 * M i j + M j j := by rw [hsym]; ring
  have hsub_quad : ∀ i j : Fin d,
      matQuad M (basisVec d i - basisVec d j) = M i i - 2 * M i j + M j j := fun i j ↦ by
    have hsym : M j i = M i j := congrFun (congrFun hMs i) j
    have hval : ∀ a : Fin d, (basisVec d i - basisVec d j) a =
        (if a = i then (1 : ℝ) else 0) - (if a = j then (1 : ℝ) else 0) := fun a ↦ by
      simp [basisVec]
    simp only [matQuad, hval]
    have hrow : ∀ a : Fin d,
        ∑ q : Fin d, M a q * ((if q = i then 1 else 0) - (if q = j then 1 else 0)) =
        M a i - M a j := fun a ↦ by
      simp [mul_sub, Finset.sum_sub_distrib]
    calc ∑ p : Fin d, ∑ q : Fin d,
          M p q * ((if q = i then 1 else 0) - (if q = j then 1 else 0)) *
            ((if p = i then 1 else 0) - (if p = j then 1 else 0))
        = ∑ p : Fin d, (M p i - M p j) * ((if p = i then 1 else 0) - (if p = j then 1 else 0)) := by
            refine Finset.sum_congr rfl fun p _ ↦ ?_
            rw [← Finset.sum_mul, hrow p]
      _ = M i i - M i j - M j i + M j j := by
            simp [mul_sub, Finset.sum_sub_distrib]; ring
      _ = M i i - 2 * M i j + M j j := by rw [hsym]; ring
  have hpar : ‖basisVec d r + basisVec d c‖ ^ 2 + ‖basisVec d r - basisVec d c‖ ^ 2 = 4 := by
    have h := parallelogram_law_with_norm ℝ (basisVec d r) (basisVec d c)
    rw [he_norm r, he_norm c] at h
    nlinarith
  have h1 := hK (basisVec d r + basisVec d c)
  have h2 := hK (basisVec d r - basisVec d c)
  rw [he_quad r c] at h1
  rw [hsub_quad r c] at h2
  have h4 : |4 * M r c| ≤ |M r r + 2 * M r c + M c c| + |M r r - 2 * M r c + M c c| := by
    have : 4 * M r c = (M r r + 2 * M r c + M c c) - (M r r - 2 * M r c + M c c) := by ring
    rw [this]; exact abs_sub _ _
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h4
  have hsum := add_le_add h1 h2
  rw [← mul_add, hpar] at hsum
  linarith

/-- Compactness extraction for uniformly bounded sequences of symmetric `d × d` matrices. -/
lemma exists_subseq_symm_matrix {Ms : ℕ → Matrix (Fin d) (Fin d) ℝ} {K : ℝ}
    (hMs : ∀ k, (Ms k).IsSymm)
    (hbd : ∀ k (v : MultiState d), |matQuad (Ms k) v| ≤ K * ‖v‖ ^ 2) :
    ∃ (M : Matrix (Fin d) (Fin d) ℝ) (φ : ℕ → ℕ),
      M.IsSymm ∧ StrictMono φ ∧
        ∀ r c : Fin d, Tendsto (fun k ↦ Ms (φ k) r c) atTop (𝓝 (M r c)) := by
  let S : Set (Fin d × Fin d → ℝ) := Set.pi univ fun _ ↦ Icc (-K) K
  have hS_comp : IsCompact S := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hmem : ∀ k, (fun ij : Fin d × Fin d ↦ Ms k ij.1 ij.2) ∈ S := fun k ij _ ↦
    abs_le.mp (abs_entry_le_of_abs_matQuad_le (hMs k) (hbd k) ij.1 ij.2)
  obtain ⟨f, _, φ, hφ_mono, hφ_tend⟩ := hS_comp.tendsto_subseq hmem
  let M : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun r c ↦ f (r, c)
  have hM_tend : ∀ r c : Fin d, Tendsto (fun k ↦ Ms (φ k) r c) atTop (𝓝 (M r c)) := fun r c ↦
    (tendsto_pi_nhds.mp hφ_tend) (r, c)
  have hM_symm : M.IsSymm := by
    ext r c
    have h1 := hM_tend c r
    have h2 := hM_tend r c
    have heq : (fun k ↦ Ms (φ k) c r) = fun k ↦ Ms (φ k) r c := by
      ext k; exact congrFun (congrFun (hMs (φ k)) r) c
    rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  exact ⟨M, φ, hM_symm, hφ_mono, hM_tend⟩

/-- Lower quadratic bound from `C`-semiconvexity at any twice-differentiable point. -/
lemma matQuad_ge_of_semiconvex_taylor {n : ℕ} {C : ℝ} {U : Set (MultiState n)}
    {φ : MultiState n → ℝ} {x p : MultiState n} {M : Matrix (Fin n) (Fin n) ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hx : x ∈ U)
    (hφ_sc : IsSemiconvexOn C U φ) (hφ_cont : ContinuousOn φ U)
    (htay : ∀ ε > 0, ∃ δ > 0, ∀ y : MultiState n, dist y x < δ →
      |φ y - (φ x + ⟪p, y - x⟫_ℝ + (1 / 2 : ℝ) * matQuad M (y - x))| ≤
        ε * ‖y - x‖ ^ 2) :
    ∀ v : MultiState n, -C * ‖v‖ ^ 2 ≤ matQuad M v := by
  obtain ⟨q, hq⟩ := hφ_sc.exists_subgradient_lower_bound hU_open hU_conv hφ_cont hx
  -- First show `q = p` by directional limit `t → 0⁺`.
  have hqp : q = p := by
    by_contra hne
    have hd_pos : 0 < ‖q - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    obtain ⟨δ₁, hδ₁, h1⟩ := htay 1 one_pos
    obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ := Metric.isOpen_iff.mp hU_open x hx
    let ε_qp : ℝ := 1
    let c₀ : ℝ := max (|C|) (|matQuad M (q - p)| / ‖q - p‖ ^ 2) + 1
    have hc₀_pos : 0 < c₀ := by positivity
    let t' : ℝ := min (min δ₁ δ₂ / (2 * ‖q - p‖)) (1 / (2 * (c₀ + ε_qp)))
    have ht'_pos : 0 < t' := lt_min (by positivity) (by positivity)
    let y : MultiState n := x + t' • (q - p)
    have hnorm_y : ‖y - x‖ = t' * ‖q - p‖ := by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht'_pos.le]
    have hlt_min : dist y x < min δ₁ δ₂ := by
      rw [dist_eq_norm, hnorm_y]
      have hle : t' ≤ min δ₁ δ₂ / (2 * ‖q - p‖) := min_le_left _ _
      have hm := mul_le_mul_of_nonneg_right hle hd_pos.le
      have heq : min δ₁ δ₂ / (2 * ‖q - p‖) * ‖q - p‖ = min δ₁ δ₂ / 2 := by
        field_simp [hd_pos.ne']
      linarith [lt_min hδ₁ hδ₂]
    have hy_U : y ∈ U := hδ₂_sub (hlt_min.trans_le (min_le_right _ _))
    have hlo := hq y hy_U
    have hhi := (abs_le.mp (h1 y (hlt_min.trans_le (min_le_left _ _)))).2
    have hqm : matQuad M (t' • (q - p)) = t' ^ 2 * matQuad M (q - p) := by
      simp only [matQuad, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
    have hyx : y - x = t' • (q - p) := add_sub_cancel_left x _
    rw [hyx, inner_smul_right, norm_smul, Real.norm_of_nonneg ht'_pos.le] at hlo
    rw [hyx, inner_smul_right, hqm, norm_smul, Real.norm_of_nonneg ht'_pos.le] at hhi
    have hdiff : t' * ‖q - p‖ ^ 2 ≤
        t' ^ 2 * ((C / 2 + ε_qp) * ‖q - p‖ ^ 2 + (1 / 2) * matQuad M (q - p)) := by
      have : ⟪q, q - p⟫_ℝ - ⟪p, q - p⟫_ℝ = ‖q - p‖ ^ 2 := by
        rw [← inner_sub_left, real_inner_self_eq_norm_sq]
      nlinarith
    have hbd_c : (C / 2 + ε_qp) * ‖q - p‖ ^ 2 + (1 / 2) * matQuad M (q - p) ≤
        (c₀ + ε_qp) * ‖q - p‖ ^ 2 := by
      have h1' : C ≤ c₀ := (le_abs_self C).trans ((le_max_left _ _).trans (by dsimp [c₀]; linarith))
      have h2' : matQuad M (q - p) ≤ c₀ * ‖q - p‖ ^ 2 := by
        have hle : |matQuad M (q - p)| / ‖q - p‖ ^ 2 ≤ c₀ :=
          (le_max_right (|C|) _).trans (by dsimp [c₀]; linarith)
        exact (le_abs_self _).trans ((div_le_iff₀ (sq_pos_of_pos hd_pos)).mp hle)
      nlinarith [sq_nonneg ‖q - p‖]
    have ht'_bd : t' * (c₀ + ε_qp) ≤ 1 / 2 := by
      have hpos : 0 < c₀ + ε_qp := by dsimp [ε_qp]; positivity
      have hle : t' ≤ 1 / (2 * (c₀ + ε_qp)) := min_le_right _ _
      have hm := mul_le_mul_of_nonneg_right hle hpos.le
      have heq : 1 / (2 * (c₀ + ε_qp)) * (c₀ + ε_qp) = 1 / 2 := by field_simp [hpos.ne']
      linarith
    have ht'2 : t' ^ 2 * ((c₀ + ε_qp) * ‖q - p‖ ^ 2) ≤ (t' / 2) * ‖q - p‖ ^ 2 := by
      have : t' * ((c₀ + ε_qp) * ‖q - p‖ ^ 2) ≤ (1 / 2 : ℝ) * ‖q - p‖ ^ 2 := by
        nlinarith [sq_nonneg ‖q - p‖]
      nlinarith
    have ht'3 : t' ^ 2 * ((C / 2 + ε_qp) * ‖q - p‖ ^ 2 + (1 / 2) * matQuad M (q - p)) ≤
        t' ^ 2 * ((c₀ + ε_qp) * ‖q - p‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hbd_c (sq_nonneg t')
    nlinarith [sq_pos_of_pos hd_pos]
  subst hqp
  intro v
  by_cases hv : v = 0
  · subst hv; simp [matQuad]
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hle_eps : ∀ ε > 0, -C * ‖v‖ ^ 2 - 2 * ε * ‖v‖ ^ 2 ≤ matQuad M v := fun ε hε ↦ by
      obtain ⟨δ₁, hδ₁, h1⟩ := htay ε hε
      obtain ⟨δ₂, hδ₂, hδ₂_sub⟩ := Metric.isOpen_iff.mp hU_open x hx
      let t : ℝ := min δ₁ δ₂ / (2 * ‖v‖)
      have ht_pos : 0 < t := by positivity
      let y : MultiState n := x + t • v
      have hnorm_y : ‖y - x‖ = t * ‖v‖ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
      have hlt_min : dist y x < min δ₁ δ₂ := by
        rw [dist_eq_norm, hnorm_y]
        have heq : t * ‖v‖ = min δ₁ δ₂ / 2 := by dsimp [t]; field_simp [hv_pos.ne']
        linarith [lt_min hδ₁ hδ₂]
      have hlo := hq y (hδ₂_sub (hlt_min.trans_le (min_le_right _ _)))
      have hhi := (abs_le.mp (h1 y (hlt_min.trans_le (min_le_left _ _)))).2
      have hqm : matQuad M (t • v) = t ^ 2 * matQuad M v := by
        simp only [matQuad, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
      have hyx : y - x = t • v := add_sub_cancel_left x _
      rw [hyx, inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le] at hlo
      rw [hyx, inner_smul_right, hqm, norm_smul, Real.norm_of_nonneg ht_pos.le] at hhi
      have ht2_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
      nlinarith
    have hfin : -C * ‖v‖ ^ 2 - matQuad M v ≤ 0 :=
      le_of_forall_pos_le_add fun η hη ↦ by
        have := hle_eps (η / (2 * ‖v‖ ^ 2)) (by positivity)
        have heq : 2 * (η / (2 * ‖v‖ ^ 2)) * ‖v‖ ^ 2 = η := by
          field_simp [(sq_pos_of_pos hv_pos).ne']
        linarith
    linarith

/-- Second-order Taylor expansion of a function on `MultiState n` gives an exact elliptic
superjet `IsMultiEllipticSuperjet S` (in fact globally on any set `S`). -/
lemma elliptic_superjet_of_taylor {S : Set (MultiState d)} {u : MultiState d → ℝ}
    {x p : MultiState d} {M : Matrix (Fin d) (Fin d) ℝ} (hMs : M.IsSymm)
    (htay : ∀ ε > 0, ∃ δ > 0, ∀ y : MultiState d, dist y x < δ →
      |u y - (u x + ⟪p, y - x⟫_ℝ + (1 / 2 : ℝ) * matQuad M (y - x))| ≤ ε * ‖y - x‖ ^ 2) :
    IsMultiEllipticSuperjet S u x p M :=
  ⟨hMs, fun ε hε ↦ by
    obtain ⟨δ, hδ, h⟩ := htay ε hε
    exact ⟨δ, hδ, fun y _ hy ↦ by linarith [(abs_le.mp (h y hy)).2]⟩⟩

/-- Second-order Taylor expansion of a function on `MultiState n` gives an exact elliptic
subjet `IsMultiEllipticSubjet S`. -/
lemma elliptic_subjet_of_taylor {S : Set (MultiState d)} {v : MultiState d → ℝ}
    {x p : MultiState d} {M : Matrix (Fin d) (Fin d) ℝ} (hMs : M.IsSymm)
    (htay : ∀ ε > 0, ∃ δ > 0, ∀ y : MultiState d, dist y x < δ →
      |v y - (v x + ⟪p, y - x⟫_ℝ + (1 / 2 : ℝ) * matQuad M (y - x))| ≤ ε * ‖y - x‖ ^ 2) :
    IsMultiEllipticSubjet S v x p M :=
  ⟨hMs, fun ε hε ↦ by
    obtain ⟨δ, hδ, h⟩ := htay ε hε
    exact ⟨δ, hδ, fun y _ hy ↦ by linarith [(abs_le.mp (h y hy)).1]⟩⟩

/-- **Space-time Taylor expansion implies parabolic superjet.**
Any full space-time second-order Taylor expansion on `MultiState (1 + d)` at `(t, x)` immediately
yields an exact Crandall–Ishii–Lions parabolic superjet `(a, p, X) ∈ 𝒫^{2,+}_Q w(t, x)` (where
`a` is the time slope, `p` is the spatial gradient, and `X` is the spatial `d × d` Hessian block).
The time-time and time-space quadratic terms are `o(|s - t| + ‖y - x‖²)` as `(s, y) → (t, x)`. -/
lemma parabolic_superjet_of_spacetime_taylor {Q : Set (ℝ × MultiState d)}
    {w : ℝ → MultiState d → ℝ} {t : ℝ} {x p : MultiState d} {a : ℝ}
    {H : Matrix (Fin (1 + d)) (Fin (1 + d)) ℝ} (hHs : H.IsSymm)
    (htay : ∀ ε > 0, ∃ δ > 0, ∀ (s : ℝ) (y : MultiState d),
      dist (s, y) (t, x) < δ →
        let Δ : MultiState (1 + d) :=
          (EuclideanSpace.equiv (Fin (1 + d)) ℝ).symm
            (Fin.addCases (fun _ ↦ s - t) (fun i ↦ y i - x i))
        |w s y - (w t x + a * (s - t) + ⟪p, y - x⟫_ℝ + (1 / 2 : ℝ) * matQuad H Δ)| ≤
          ε * ((s - t) ^ 2 + ‖y - x‖ ^ 2)) :
    let X : Matrix (Fin d) (Fin d) ℝ :=
      Matrix.of fun r c ↦ H (Fin.natAdd 1 r) (Fin.natAdd 1 c)
    IsMultiParabolicSuperjet Q w t x a p X := by
  intro X
  have hXs : X.IsSymm := by
    ext r c; exact congrFun (congrFun hHs (Fin.natAdd 1 r)) (Fin.natAdd 1 c)
  refine ⟨hXs, fun ε hε ↦ ?_⟩
  obtain ⟨δ₁, hδ₁, hbd⟩ := htay (ε / 2) (half_pos hε)
  let c_tt : ℝ := |H 0 0|
  let r_ts : ℝ := ∑ i : Fin d, |H 0 (Fin.natAdd 1 i)|
  let δ₂ : ℝ := min 1 (min (ε / (2 * (c_tt + 1))) (ε ^ 2 / (2 * (r_ts ^ 2 + 1))))
  have hδ₂ : 0 < δ₂ := lt_min one_pos (lt_min (by positivity) (by positivity))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s y _ hdist ↦ ?_⟩
  have hd1 : dist (s, y) (t, x) < δ₁ := hdist.trans_le (min_le_left _ _)
  have hd2 : |s - t| < δ₂ :=
    (le_max_left _ _ : |s - t| ≤ dist (s, y) (t, x)).trans_lt (hdist.trans_le (min_le_right _ _))
  let Δ : MultiState (1 + d) :=
    (EuclideanSpace.equiv (Fin (1 + d)) ℝ).symm
      (Fin.addCases (fun _ ↦ s - t) (fun i ↦ y i - x i))
  have hhi := (abs_le.mp (hbd s y hd1)).2
  have hΔ_split : matQuad H Δ = H 0 0 * (s - t) ^ 2 +
      2 * (s - t) * (∑ i : Fin d, H 0 (Fin.natAdd 1 i) * (y i - x i)) +
      matQuad X (y - x) := by
    simp only [matQuad, X, Matrix.of_apply]
    rw [Fin.sum_univ_add]
    have h0 : ∑ i : Fin 1, ∑ c : Fin (1 + d), H (Fin.castAdd d i) c * Δ c * Δ (Fin.castAdd d i) =
        H 0 0 * (s - t) ^ 2 + (s - t) * ∑ j : Fin d, H 0 (Fin.natAdd 1 j) * (y j - x j) := by
      simp only [Fin.sum_univ_one]
      rw [Fin.sum_univ_add]
      simp only [Fin.sum_univ_one, Δ, euclEquiv_symm_apply, Fin.addCases_left, Finset.mul_sum]
      congr 1
      · change H 0 0 * (s - t) * (s - t) = H 0 0 * (s - t) ^ 2; ring
      · simp only [Fin.addCases_right]
        refine Finset.sum_congr rfl fun j _ ↦ by
          change H (Fin.castAdd d 0) (Fin.natAdd 1 j) * (y j - x j) * (s - t) = _
          rw [show Fin.castAdd d (0 : Fin 1) = (0 : Fin (1 + d)) from rfl]; ring
    have h1 : ∑ i : Fin d, ∑ c : Fin (1 + d), H (Fin.natAdd 1 i) c * Δ c * Δ (Fin.natAdd 1 i) =
        (s - t) * ∑ i : Fin d, H 0 (Fin.natAdd 1 i) * (y i - x i) +
        ∑ i : Fin d, ∑ j : Fin d, H (Fin.natAdd 1 i) (Fin.natAdd 1 j) * (y j - x j) *
          (y i - x i) := by
      have : ∀ i : Fin d,
          ∑ c : Fin (1 + d), H (Fin.natAdd 1 i) c * Δ c * Δ (Fin.natAdd 1 i) =
          (s - t) * (H 0 (Fin.natAdd 1 i) * (y i - x i)) +
          ∑ j : Fin d, H (Fin.natAdd 1 i) (Fin.natAdd 1 j) * (y j - x j) * (y i - x i) := by
        intro i
        rw [Fin.sum_univ_add]
        simp only [Fin.sum_univ_one, Δ, euclEquiv_symm_apply, Fin.addCases_left,
          Fin.addCases_right]
        have hsym : H (Fin.natAdd 1 i) 0 = H 0 (Fin.natAdd 1 i) :=
          congrFun (congrFun hHs 0) (Fin.natAdd 1 i)
        have h0eq : Fin.castAdd d (0 : Fin 1) = (0 : Fin (1 + d)) := rfl
        rw [h0eq, hsym]; ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h0, h1]; simp only [PiLp.sub_apply]; ring
  have htt_bd : (1 / 2 : ℝ) * (H 0 0 * (s - t) ^ 2) ≤ (ε / 4) * |s - t| := by
    have h1 : H 0 0 * (s - t) ^ 2 ≤ c_tt * |s - t| ^ 2 := by
      rw [← sq_abs (s - t)]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
    have h2 : |s - t| ≤ ε / (2 * (c_tt + 1)) :=
      hd2.le.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h3 : c_tt * |s - t| ≤ ε / 2 := by
      have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ c_tt)
      have h4 : c_tt * (ε / (2 * (c_tt + 1))) ≤ ε / 2 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [abs_nonneg (H 0 0)]
      exact this.trans h4
    nlinarith [abs_nonneg (s - t)]
  have hts_bd : (s - t) * (∑ i : Fin d, H 0 (Fin.natAdd 1 i) * (y i - x i)) ≤
      (ε / 4) * |s - t| + (ε / 2) * ‖y - x‖ ^ 2 := by
    have hsum_le : |∑ i : Fin d, H 0 (Fin.natAdd 1 i) * (y i - x i)| ≤ r_ts * ‖y - x‖ := by
      calc |∑ i : Fin d, H 0 (Fin.natAdd 1 i) * (y i - x i)|
          ≤ ∑ i : Fin d, |H 0 (Fin.natAdd 1 i) * (y i - x i)| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin d, |H 0 (Fin.natAdd 1 i)| * |y i - x i| := by
            refine Finset.sum_congr rfl fun i _ ↦ abs_mul _ _
        _ ≤ ∑ i : Fin d, |H 0 (Fin.natAdd 1 i)| * ‖y - x‖ := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            have := PiLp.norm_apply_le (y - x) i
            simpa [Real.norm_eq_abs, PiLp.sub_apply] using this
        _ = r_ts * ‖y - x‖ := (Finset.sum_mul _ _ _).symm
    have hprod : (s - t) * (∑ i : Fin d, H 0 (Fin.natAdd 1 i) * (y i - x i)) ≤
        r_ts * |s - t| * ‖y - x‖ := by
      have h1 := le_abs_self ((s - t) * ∑ i : Fin d, H 0 (Fin.natAdd 1 i) * (y i - x i))
      rw [abs_mul] at h1
      calc _ ≤ |s - t| * |∑ i : Fin d, H 0 (Fin.natAdd 1 i) * (y i - x i)| := h1
        _ ≤ |s - t| * (r_ts * ‖y - x‖) := mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
        _ = r_ts * |s - t| * ‖y - x‖ := by ring
    have ham : r_ts * |s - t| * ‖y - x‖ ≤
        (r_ts ^ 2 / (2 * ε)) * |s - t| ^ 2 + (ε / 2) * ‖y - x‖ ^ 2 := by
      have : 0 ≤ (r_ts * |s - t| - ε * ‖y - x‖) ^ 2 := sq_nonneg _
      have hdiv : 2 * ε * ((r_ts ^ 2 / (2 * ε)) * |s - t| ^ 2 + (ε / 2) * ‖y - x‖ ^ 2) =
          (r_ts * |s - t|) ^ 2 + (ε * ‖y - x‖) ^ 2 := by field_simp [hε.ne']
      nlinarith
    have hdt : (r_ts ^ 2 / (2 * ε)) * |s - t| ^ 2 ≤ (ε / 4) * |s - t| := by
      have h2 : |s - t| ≤ ε ^ 2 / (2 * (r_ts ^ 2 + 1)) :=
        hd2.le.trans ((min_le_right _ _).trans (min_le_right _ _))
      have h3 : (r_ts ^ 2 / (2 * ε)) * |s - t| ≤ ε / 4 := by
        calc (r_ts ^ 2 / (2 * ε)) * |s - t|
            ≤ (r_ts ^ 2 / (2 * ε)) * (ε ^ 2 / (2 * (r_ts ^ 2 + 1))) :=
              mul_le_mul_of_nonneg_left h2 (by positivity)
          _ = (r_ts ^ 2 / (r_ts ^ 2 + 1)) * (ε / 4) := by field_simp [hε.ne']; ring
          _ ≤ 1 * (ε / 4) := mul_le_mul_of_nonneg_right
              ((div_le_one (by positivity)).mpr (by linarith)) (by positivity)
          _ = ε / 4 := one_mul _
      nlinarith [abs_nonneg (s - t)]
    linarith
  have hsq_le : (s - t) ^ 2 ≤ |s - t| := by
    have h1 : |s - t| ≤ 1 := hd2.le.trans (min_le_left _ _)
    rw [← sq_abs (s - t)]
    nlinarith [abs_nonneg (s - t)]
  rw [hΔ_split] at hhi
  have hdt_abs : |s - t| ^ 2 = (s - t) ^ 2 := sq_abs _
  nlinarith [abs_nonneg (s - t), sq_nonneg ‖y - x‖]

end JetClosuresAndMatrixCompactness

section ProductAlexandrov

/-- Pack two vectors `x, y : MultiState n` into `MultiState (n + n)`. -/
def pairState {n : ℕ} (x y : MultiState n) : MultiState (n + n) :=
  (EuclideanSpace.equiv (Fin (n + n)) ℝ).symm (Fin.addCases (fun i ↦ x i) (fun i ↦ y i))

/-- First projection `MultiState (n + n) → MultiState n`. -/
def fstState {n : ℕ} (z : MultiState (n + n)) : MultiState n :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ z (Fin.castAdd n i))

/-- Second projection `MultiState (n + n) → MultiState n`. -/
def sndState {n : ℕ} (z : MultiState (n + n)) : MultiState n :=
  (EuclideanSpace.equiv (Fin n) ℝ).symm (fun i ↦ z (Fin.natAdd n i))

lemma pairState_castAdd {n : ℕ} (x y : MultiState n) (a : Fin n) :
    pairState x y (Fin.castAdd n a) = x a := by
  simp [pairState]

lemma pairState_natAdd {n : ℕ} (x y : MultiState n) (b : Fin n) :
    pairState x y (Fin.natAdd n b) = y b := by
  unfold pairState
  change Fin.addCases (fun i ↦ x i) (fun i ↦ y i) (Fin.natAdd n b) = y b
  exact Fin.addCases_right b

@[simp] lemma fstState_pairState {n : ℕ} (x y : MultiState n) :
    fstState (pairState x y) = x := by
  ext j
  exact pairState_castAdd x y j

@[simp] lemma sndState_pairState {n : ℕ} (x y : MultiState n) :
    sndState (pairState x y) = y := by
  ext j
  exact pairState_natAdd x y j

@[simp] lemma pairState_fst_snd {n : ℕ} (z : MultiState (n + n)) :
    pairState (fstState z) (sndState z) = z := by
  ext i
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
  · exact pairState_castAdd (fstState z) (sndState z) a
  · exact pairState_natAdd (fstState z) (sndState z) b

lemma pairState_add {n : ℕ} (x₁ y₁ x₂ y₂ : MultiState n) :
    pairState x₁ y₁ + pairState x₂ y₂ = pairState (x₁ + x₂) (y₁ + y₂) := by
  ext i; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
  · change (pairState x₁ y₁) (Fin.castAdd n a) + (pairState x₂ y₂) (Fin.castAdd n a) =
      (pairState (x₁ + x₂) (y₁ + y₂)) (Fin.castAdd n a); simp [pairState_castAdd]
  · change (pairState x₁ y₁) (Fin.natAdd n b) + (pairState x₂ y₂) (Fin.natAdd n b) =
      (pairState (x₁ + x₂) (y₁ + y₂)) (Fin.natAdd n b); simp [pairState_natAdd]

lemma pairState_sub {n : ℕ} (x₁ y₁ x₂ y₂ : MultiState n) :
    pairState x₁ y₁ - pairState x₂ y₂ = pairState (x₁ - x₂) (y₁ - y₂) := by
  ext i; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
  · change (pairState x₁ y₁) (Fin.castAdd n a) - (pairState x₂ y₂) (Fin.castAdd n a) =
      (pairState (x₁ - x₂) (y₁ - y₂)) (Fin.castAdd n a); simp [pairState_castAdd]
  · change (pairState x₁ y₁) (Fin.natAdd n b) - (pairState x₂ y₂) (Fin.natAdd n b) =
      (pairState (x₁ - x₂) (y₁ - y₂)) (Fin.natAdd n b); simp [pairState_natAdd]

lemma pairState_smul {n : ℕ} (c : ℝ) (x y : MultiState n) :
    c • pairState x y = pairState (c • x) (c • y) := by
  ext i; refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
  · change c * (pairState x y) (Fin.castAdd n a) =
      (pairState (c • x) (c • y)) (Fin.castAdd n a); simp [pairState_castAdd]
  · change c * (pairState x y) (Fin.natAdd n b) =
      (pairState (c • x) (c • y)) (Fin.natAdd n b); simp [pairState_natAdd]

lemma norm_sq_pairState {n : ℕ} (x y : MultiState n) :
    ‖pairState x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, pairState, euclEquiv_symm_apply]
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right]

lemma inner_pairState {n : ℕ} (x₁ y₁ x₂ y₂ : MultiState n) :
    ⟪pairState x₁ y₁, pairState x₂ y₂⟫_ℝ = ⟪x₁, x₂⟫_ℝ + ⟪y₁, y₂⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, pairState,
    euclEquiv_symm_apply]
  rw [Fin.sum_univ_add]
  simp only [Fin.addCases_left, Fin.addCases_right]

/-- Measurable equivalence packing `MultiState n × MultiState n` into `MultiState (n + n)`. -/
def pairStateMeasEquiv (n : ℕ) : MultiState n × MultiState n ≃ᵐ MultiState (n + n) :=
  ((((EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.toMeasurableEquiv.prodCongr
      (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.toMeasurableEquiv).trans
      (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin n ↦ ℝ)).symm).trans
      (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) finSumFinEquiv)).trans
    (EuclideanSpace.equiv (Fin (n + n)) ℝ).symm.toHomeomorph.toMeasurableEquiv

lemma pairStateMeasEquiv_apply {n : ℕ} (p : MultiState n × MultiState n) :
    pairStateMeasEquiv n p = pairState p.1 p.2 := by
  ext i
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) i
  · rw [pairState_castAdd, pairStateMeasEquiv]
    change (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) finSumFinEquiv) _
      (finSumFinEquiv (Sum.inl a)) = p.1.ofLp a
    rw [MeasurableEquiv.piCongrLeft_apply_apply]; rfl
  · rw [pairState_natAdd, pairStateMeasEquiv]
    change (MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) finSumFinEquiv) _
      (finSumFinEquiv (Sum.inr b)) = p.2.ofLp b
    rw [MeasurableEquiv.piCongrLeft_apply_apply]; rfl

/-- The bijection `pairState` preserves Lebesgue measure (`MultiState n × MultiState n →
MultiState (n + n)`). -/
lemma measurePreserving_pairStateMeasEquiv (n : ℕ) :
    MeasurePreserving (pairStateMeasEquiv n) (volume.prod volume) volume := by
  have hmp1 := volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin n ⊕ Fin n ↦ ℝ)
  have hmp2 := volume_measurePreserving_piCongrLeft (fun _ : Fin (n + n) ↦ ℝ) finSumFinEquiv
  have hmp_p : MeasurePreserving (fun p : MultiState n × MultiState n ↦
      (WithLp.ofLp p.1, WithLp.ofLp p.2)) (volume.prod volume) (volume.prod volume) :=
    (PiLp.volume_preserving_ofLp (Fin n)).prod (PiLp.volume_preserving_ofLp (Fin n))
  exact (PiLp.volume_preserving_toLp (Fin (n + n))).comp ((hmp2.comp hmp1).comp hmp_p)

private lemma pair_max_grad_fst {n : ℕ} {w₁ w₂ : MultiState n → ℝ}
    {x y xstar ystar p₁ q₁ q₂ : MultiState n}
    {A M₁ : Matrix (Fin n) (Fin n) ℝ} {L_A γ rk : ℝ}
    (hAs : A.IsSymm) (hLA_nn : 0 ≤ L_A) (hγ_pos : 0 < γ) (hrk_pos : 0 < rk)
    (hLA_bd : ∀ v : MultiState n, matQuad A v ≤ L_A * ‖v‖ ^ 2)
    (hdist : ‖pairState x y - pairState xstar ystar‖ < rk / 4)
    (hq_max : ∀ x' y', pairState x' y' ∈ closedBall (pairState xstar ystar) rk →
      w₁ x' + w₂ y' - (1 / 2 : ℝ) * matQuad A (x' - y') -
        γ * ‖pairState x' y' - pairState xstar ystar‖ ^ 2 - (⟪q₁, x'⟫_ℝ + ⟪q₂, y'⟫_ℝ) ≤
      w₁ x + w₂ y - (1 / 2 : ℝ) * matQuad A (x - y) -
        γ * ‖pairState x y - pairState xstar ystar‖ ^ 2 - (⟪q₁, x⟫_ℝ + ⟪q₂, y⟫_ℝ))
    (hM₁_tay : ∀ ε > 0, ∃ δ > 0, ∀ x', dist x' x < δ →
      |w₁ x' - (w₁ x + ⟪p₁, x' - x⟫_ℝ + (1 / 2 : ℝ) * matQuad M₁ (x' - x))| ≤
        ε * ‖x' - x‖ ^ 2) :
    p₁ = q₁ + (EuclideanSpace.equiv (Fin n) ℝ).symm (A.mulVec (WithLp.ofLp (x - y))) +
      (2 * γ) • (x - xstar) := by
  let A_op : MultiState n → MultiState n := fun v ↦
    (EuclideanSpace.equiv (Fin n) ℝ).symm (A.mulVec (WithLp.ofLp v))
  have hA_ip : ∀ u v : MultiState n, ⟪A_op u, v⟫_ℝ = ∑ i, ∑ j, A i j * u j * v i := by
    intro u v
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, A_op,
      euclEquiv_symm_apply, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hA_q : ∀ v : MultiState n, ⟪A_op v, v⟫_ℝ = matQuad A v := fun v ↦ by
    rw [hA_ip]; rfl
  have hA_sym : ∀ u v : MultiState n, ⟪A_op u, v⟫_ℝ = ⟪u, A_op v⟫_ℝ := fun u v ↦ by
    rw [hA_ip, real_inner_comm, hA_ip, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have := congrFun (congrFun hAs j) i
    simp only [Matrix.transpose_apply] at this; rw [this]; ring
  have hA_add : ∀ u v, A_op (u + v) = A_op u + A_op v := fun u v ↦ by
    ext i; simp [A_op, Matrix.mulVec_add]
  have hA_smul : ∀ (c : ℝ) u, A_op (c • u) = c • A_op u := fun c u ↦ by
    ext i; simp [A_op, Matrix.mulVec_smul]
  let g₁ := q₁ + A_op (x - y) + (2 * γ) • (x - xstar)
  by_contra hne
  let v := p₁ - g₁
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  obtain ⟨δ₁, hδ₁, h1⟩ := hM₁_tay 1 one_pos
  have hopt : ∀ t : ℝ, 0 < t → t * ‖v‖ < min δ₁ (rk / 2) →
      t * ‖v‖ ^ 2 ≤ t ^ 2 * ((1 + (1 / 2) * L_A + γ) * ‖v‖ ^ 2 +
        (1 / 2) * |matQuad M₁ v|) := fun t ht hlt ↦ by
    have hz'_cb : pairState (x + t • v) y ∈ closedBall (pairState xstar ystar) rk := by
      rw [mem_closedBall, dist_eq_norm]
      have hsub : pairState (x + t • v) y - pairState xstar ystar =
          (pairState x y - pairState xstar ystar) + pairState (t • v) 0 := by
        rw [pairState_sub, pairState_sub, pairState_add]
        exact congrArg₂ pairState (by abel) (by abel)
      rw [hsub]
      have hpn : ‖pairState (t • v) 0‖ = t * ‖v‖ := by
        have h := norm_sq_pairState (t • v) (0 : MultiState n)
        rw [norm_zero, zero_pow two_ne_zero, add_zero,
          norm_smul, Real.norm_of_nonneg ht.le] at h
        exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg ht.le (norm_nonneg v))).mp h
      have htri := norm_add_le (pairState x y - pairState xstar ystar) (pairState (t • v) 0)
      rw [hpn] at htri
      exact htri.trans (by linarith [hdist, hlt.trans_le (min_le_right _ _), hrk_pos])
    have hmx := hq_max (x + t • v) y hz'_cb
    have hlo := (abs_le.mp (h1 (x + t • v) (by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le]
      exact hlt.trans_le (min_le_left _ _)))).1
    have hq_exp : matQuad A ((x + t • v) - y) =
        matQuad A (x - y) + 2 * t * ⟪A_op (x - y), v⟫_ℝ + t ^ 2 * matQuad A v := by
      rw [show (x + t • v) - y = (x - y) + t • v by abel, ← hA_q, hA_add, hA_smul]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real]
      rw [hA_q (x - y), hA_q v, hA_sym v (x - y), real_inner_comm v (A_op (x - y))]; ring
    have hnorm_exp : ‖pairState (x + t • v) y - pairState xstar ystar‖ ^ 2 =
        ‖pairState x y - pairState xstar ystar‖ ^ 2 + 2 * t * ⟪x - xstar, v⟫_ℝ +
          t ^ 2 * ‖v‖ ^ 2 := by
      rw [pairState_sub, pairState_sub, norm_sq_pairState, norm_sq_pairState,
        show x + t • v - xstar = (x - xstar) + t • v by abel,
        norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg ht.le, mul_pow]; ring
    have hqm1 : matQuad M₁ (t • v) = t ^ 2 * matQuad M₁ v := by
      simp only [matQuad, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [add_sub_cancel_left, inner_smul_right, hqm1, norm_smul,
      Real.norm_of_nonneg ht.le, mul_pow] at hlo
    rw [hq_exp, hnorm_exp, inner_add_right, inner_smul_right] at hmx
    have hg_ip : ⟪g₁, v⟫_ℝ = ⟪q₁, v⟫_ℝ + ⟪A_op (x - y), v⟫_ℝ + 2 * γ * ⟪x - xstar, v⟫_ℝ := by
      simp only [g₁, inner_add_left, inner_smul_left, RCLike.conj_to_real]
    have htg : t * ⟪g₁, v⟫_ℝ = t * ⟪q₁, v⟫_ℝ + t * ⟪A_op (x - y), v⟫_ℝ +
        2 * t * γ * ⟪x - xstar, v⟫_ℝ := by rw [hg_ip]; ring
    have hv_ip : ⟪p₁, v⟫_ℝ - ⟪g₁, v⟫_ℝ = ‖v‖ ^ 2 := by
      rw [← inner_sub_left, real_inner_self_eq_norm_sq]
    have hlin1 : t * (⟪p₁, v⟫_ℝ - ⟪g₁, v⟫_ℝ) ≤
        t ^ 2 * (‖v‖ ^ 2 + (1 / 2) * matQuad A v + γ * ‖v‖ ^ 2 - (1 / 2) * matQuad M₁ v) := by
      linarith [hmx, hlo, htg]
    rw [hv_ip] at hlin1
    exact hlin1.trans (mul_le_mul_of_nonneg_left
      (by linarith [hLA_bd v, neg_abs_le (matQuad M₁ v)]) (sq_nonneg t))
  let K_bd : ℝ := (1 + (1 / 2) * L_A + γ) * ‖v‖ ^ 2 + (1 / 2) * |matQuad M₁ v| + 1
  have hK_pos : 0 < K_bd := by
    dsimp only [K_bd]; nlinarith [hLA_nn, hγ_pos, sq_nonneg ‖v‖, abs_nonneg (matQuad M₁ v)]
  let t : ℝ := min (min δ₁ (rk / 2) / (2 * ‖v‖)) (‖v‖ ^ 2 / (2 * K_bd))
  have hdm : 0 < min δ₁ (rk / 2) := lt_min hδ₁ (half_pos hrk_pos)
  have ht_pos : 0 < t := lt_min (div_pos hdm (mul_pos two_pos hv_pos))
    (div_pos (sq_pos_of_pos hv_pos) (mul_pos two_pos hK_pos))
  have hlt : t * ‖v‖ < min δ₁ (rk / 2) := by
    have hm := mul_le_mul_of_nonneg_right (min_le_left _ _ : t ≤ _) hv_pos.le
    have heq : min δ₁ (rk / 2) / (2 * ‖v‖) * ‖v‖ = min δ₁ (rk / 2) / 2 := by
      field_simp [hv_pos.ne']
    linarith
  have h2' : t * K_bd ≤ ‖v‖ ^ 2 / 2 := by
    have hm := mul_le_mul_of_nonneg_right (min_le_right _ _ : t ≤ _) hK_pos.le
    have heq : ‖v‖ ^ 2 / (2 * K_bd) * K_bd = ‖v‖ ^ 2 / 2 := by field_simp [hK_pos.ne']
    linarith
  have hstep : t * ‖v‖ ^ 2 ≤ t ^ 2 * K_bd :=
    (hopt t ht_pos hlt).trans
      (mul_le_mul_of_nonneg_left (by dsimp [K_bd]; linarith) (sq_nonneg t))
  have hstep2 : t ^ 2 * K_bd ≤ t * (‖v‖ ^ 2 / 2) := by
    have := mul_le_mul_of_nonneg_left h2' ht_pos.le; linarith
  have hlt_v : t * (‖v‖ ^ 2 / 2) < t * ‖v‖ ^ 2 :=
    mul_lt_mul_of_pos_left (by linarith [sq_pos_of_pos hv_pos]) ht_pos
  exact absurd (hstep.trans_lt (hstep2.trans_lt hlt_v)) (lt_irrefl _)

private lemma pair_max_hess_le {n : ℕ} {w₁ w₂ : MultiState n → ℝ}
    {x y xstar ystar p₁ p₂ q₁ q₂ : MultiState n}
    {A M₁ M₂ : Matrix (Fin n) (Fin n) ℝ} {γ rk : ℝ}
    (hAs : A.IsSymm) (hrk_pos : 0 < rk)
    (hdist : ‖pairState x y - pairState xstar ystar‖ < rk / 4)
    (hq_max : ∀ x' y', pairState x' y' ∈ closedBall (pairState xstar ystar) rk →
      w₁ x' + w₂ y' - (1 / 2 : ℝ) * matQuad A (x' - y') -
        γ * ‖pairState x' y' - pairState xstar ystar‖ ^ 2 - (⟪q₁, x'⟫_ℝ + ⟪q₂, y'⟫_ℝ) ≤
      w₁ x + w₂ y - (1 / 2 : ℝ) * matQuad A (x - y) -
        γ * ‖pairState x y - pairState xstar ystar‖ ^ 2 - (⟪q₁, x⟫_ℝ + ⟪q₂, y⟫_ℝ))
    (hM₁_tay : ∀ ε > 0, ∃ δ > 0, ∀ x', dist x' x < δ →
      |w₁ x' - (w₁ x + ⟪p₁, x' - x⟫_ℝ + (1 / 2 : ℝ) * matQuad M₁ (x' - x))| ≤
        ε * ‖x' - x‖ ^ 2)
    (hM₂_tay : ∀ ε > 0, ∃ δ > 0, ∀ y', dist y' y < δ →
      |w₂ y' - (w₂ y + ⟪p₂, y' - y⟫_ℝ + (1 / 2 : ℝ) * matQuad M₂ (y' - y))| ≤
        ε * ‖y' - y‖ ^ 2)
    (hgrad_1 : p₁ = q₁ + (EuclideanSpace.equiv (Fin n) ℝ).symm (A.mulVec (WithLp.ofLp (x - y))) +
      (2 * γ) • (x - xstar))
    (hgrad_2 : p₂ = q₂ - (EuclideanSpace.equiv (Fin n) ℝ).symm (A.mulVec (WithLp.ofLp (x - y))) +
      (2 * γ) • (y - ystar)) :
    ∀ ξ η : MultiState n,
      matQuad M₁ ξ + matQuad M₂ η ≤ matQuad A (ξ - η) + 2 * γ * (‖ξ‖ ^ 2 + ‖η‖ ^ 2) := by
  let A_op : MultiState n → MultiState n := fun v ↦
    (EuclideanSpace.equiv (Fin n) ℝ).symm (A.mulVec (WithLp.ofLp v))
  have hA_ip : ∀ u v : MultiState n, ⟪A_op u, v⟫_ℝ = ∑ i, ∑ j, A i j * u j * v i := by
    intro u v
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, A_op,
      euclEquiv_symm_apply, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hA_q : ∀ v : MultiState n, ⟪A_op v, v⟫_ℝ = matQuad A v := fun v ↦ by rw [hA_ip]; rfl
  have hA_sym : ∀ u v : MultiState n, ⟪A_op u, v⟫_ℝ = ⟪u, A_op v⟫_ℝ := fun u v ↦ by
    rw [hA_ip, real_inner_comm, hA_ip, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have := congrFun (congrFun hAs j) i
    simp only [Matrix.transpose_apply] at this; rw [this]; ring
  have hA_add : ∀ u v, A_op (u + v) = A_op u + A_op v := fun u v ↦ by
    ext i; simp [A_op, Matrix.mulVec_add]
  have hA_smul : ∀ (c : ℝ) u, A_op (c • u) = c • A_op u := fun c u ↦ by
    ext i; simp [A_op, Matrix.mulVec_smul]
  intro ξ η
  by_cases h0 : ξ = 0 ∧ η = 0
  · rcases h0 with ⟨rfl, rfl⟩; simp [matQuad]
  · have hnorm_pos : 0 < ‖pairState ξ η‖ := by
      refine norm_pos_iff.mpr fun heq ↦ h0 ⟨?_, ?_⟩
      · ext i; simpa [pairState_castAdd] using congrArg (fun z ↦ z (Fin.castAdd n i)) heq
      · ext i; simpa [pairState_natAdd] using congrArg (fun z ↦ z (Fin.natAdd n i)) heq
    have hle_eps : ∀ ε > 0, matQuad M₁ ξ + matQuad M₂ η - 4 * ε * (‖ξ‖ ^ 2 + ‖η‖ ^ 2) ≤
        matQuad A (ξ - η) + 2 * γ * (‖ξ‖ ^ 2 + ‖η‖ ^ 2) := fun ε hε ↦ by
      obtain ⟨δ₁, hδ₁, h1⟩ := hM₁_tay ε hε
      obtain ⟨δ₂, hδ₂, h2⟩ := hM₂_tay ε hε
      let δ_m : ℝ := min (min δ₁ δ₂) (rk / 2)
      have hδ_m : 0 < δ_m := lt_min (lt_min hδ₁ hδ₂) (half_pos hrk_pos)
      let t : ℝ := δ_m / (2 * ‖pairState ξ η‖)
      have ht_pos : 0 < t := div_pos hδ_m (mul_pos two_pos hnorm_pos)
      have ht_lt : t * ‖pairState ξ η‖ < δ_m := by
        have : t * ‖pairState ξ η‖ = δ_m / 2 := by dsimp [t]; field_simp [hnorm_pos.ne']
        linarith
      have hξ_lt : t * ‖ξ‖ < δ₁ := by
        have h := norm_sq_pairState ξ η
        have hle : ‖ξ‖ ≤ ‖pairState ξ η‖ := by
          nlinarith [norm_nonneg ξ, norm_nonneg (pairState ξ η), sq_nonneg ‖η‖]
        exact (mul_le_mul_of_nonneg_left hle ht_pos.le).trans_lt
          (ht_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
      have hη_lt : t * ‖η‖ < δ₂ := by
        have h := norm_sq_pairState ξ η
        have hle : ‖η‖ ≤ ‖pairState ξ η‖ := by
          nlinarith [norm_nonneg η, norm_nonneg (pairState ξ η), sq_nonneg ‖ξ‖]
        exact (mul_le_mul_of_nonneg_left hle ht_pos.le).trans_lt
          (ht_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
      have hsub_z : pairState (x + t • ξ) (y + t • η) - pairState xstar ystar =
          (pairState x y - pairState xstar ystar) + t • pairState ξ η := by
        rw [pairState_smul, pairState_sub, pairState_sub, pairState_add]
        exact congrArg₂ pairState (by abel) (by abel)
      have hz'_cb : pairState (x + t • ξ) (y + t • η) ∈ closedBall (pairState xstar ystar) rk := by
        rw [mem_closedBall, dist_eq_norm, hsub_z]
        exact (norm_add_le _ _).trans (by
          rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
          linarith [hdist, ht_lt.trans_le (min_le_right _ _), hrk_pos])
      have hmx := hq_max (x + t • ξ) (y + t • η) hz'_cb
      have hlo1 := (abs_le.mp (h1 (x + t • ξ) (by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
        exact hξ_lt))).1
      have hlo2 := (abs_le.mp (h2 (y + t • η) (by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht_pos.le]
        exact hη_lt))).1
      have hq_exp : matQuad A ((x + t • ξ) - (y + t • η)) =
          matQuad A (x - y) + 2 * t * ⟪A_op (x - y), ξ - η⟫_ℝ + t ^ 2 * matQuad A (ξ - η) := by
        have hadd_eq : ∀ u w : MultiState n, matQuad A (u + t • w) =
            matQuad A u + 2 * t * ⟪A_op u, w⟫_ℝ + t ^ 2 * matQuad A w := fun u w ↦ by
          rw [← hA_q (u + t • w), hA_add, hA_smul]
          simp only [inner_add_left, inner_add_right, inner_smul_left,
            inner_smul_right, RCLike.conj_to_real]
          rw [hA_q u, hA_q w, hA_sym w u, real_inner_comm w (A_op u)]; ring
        rw [show (x + t • ξ) - (y + t • η) = (x - y) + t • (ξ - η) by
          rw [smul_sub]; abel, hadd_eq (x - y) (ξ - η)]
      have hn_exp : ‖pairState (x + t • ξ) (y + t • η) - pairState xstar ystar‖ ^ 2 =
          ‖pairState x y - pairState xstar ystar‖ ^ 2 +
            2 * t * (⟪x - xstar, ξ⟫_ℝ + ⟪y - ystar, η⟫_ℝ) + t ^ 2 * (‖ξ‖ ^ 2 + ‖η‖ ^ 2) := by
        rw [hsub_z, norm_add_sq_real, inner_smul_right, norm_smul,
          Real.norm_of_nonneg ht_pos.le, mul_pow, norm_sq_pairState, pairState_sub,
          inner_pairState]; ring
      have hqm : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (w : MultiState n),
          matQuad M (t • w) = t ^ 2 * matQuad M w := fun M w ↦ by
        simp only [matQuad, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [add_sub_cancel_left, inner_smul_right, hqm M₁ ξ, norm_smul,
        Real.norm_of_nonneg ht_pos.le, mul_pow] at hlo1
      rw [add_sub_cancel_left, inner_smul_right, hqm M₂ η, norm_smul,
        Real.norm_of_nonneg ht_pos.le, mul_pow] at hlo2
      rw [hq_exp, hn_exp, inner_add_right, inner_add_right, inner_smul_right,
        inner_smul_right] at hmx
      have hg_cancel : ⟪p₁, ξ⟫_ℝ + ⟪p₂, η⟫_ℝ =
          ⟪q₁, ξ⟫_ℝ + ⟪q₂, η⟫_ℝ + ⟪A_op (x - y), ξ - η⟫_ℝ +
            2 * γ * (⟪x - xstar, ξ⟫_ℝ + ⟪y - ystar, η⟫_ℝ) := by
        rw [hgrad_1, hgrad_2]
        simp only [inner_add_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
          inner_sub_right]; ring
      have htg : t * (⟪p₁, ξ⟫_ℝ + ⟪p₂, η⟫_ℝ) =
          t * (⟪q₁, ξ⟫_ℝ + ⟪q₂, η⟫_ℝ) + t * ⟪A_op (x - y), ξ - η⟫_ℝ +
            2 * t * γ * (⟪x - xstar, ξ⟫_ℝ + ⟪y - ystar, η⟫_ℝ) := by rw [hg_cancel]; ring
      have hεnn := mul_nonneg (sq_nonneg t)
        (mul_nonneg hε.le (add_nonneg (sq_nonneg ‖ξ‖) (sq_nonneg ‖η‖)))
      have hsq : t ^ 2 * (matQuad M₁ ξ + matQuad M₂ η - 4 * ε * (‖ξ‖ ^ 2 + ‖η‖ ^ 2)) ≤
          t ^ 2 * (matQuad A (ξ - η) + 2 * γ * (‖ξ‖ ^ 2 + ‖η‖ ^ 2)) := by
        linarith [hmx, hlo1, hlo2, htg, hεnn]
      exact le_of_mul_le_mul_left hsq (sq_pos_of_pos ht_pos)
    have hfin : matQuad M₁ ξ + matQuad M₂ η -
        (matQuad A (ξ - η) + 2 * γ * (‖ξ‖ ^ 2 + ‖η‖ ^ 2)) ≤ 0 :=
      le_of_forall_pos_le_add fun ε hε ↦ by
        have := hle_eps (ε / (4 * (‖ξ‖ ^ 2 + ‖η‖ ^ 2) + 1)) (by positivity)
        have hbd : 4 * (ε / (4 * (‖ξ‖ ^ 2 + ‖η‖ ^ 2) + 1)) * (‖ξ‖ ^ 2 + ‖η‖ ^ 2) ≤ ε := by
          have h1' : 4 * (‖ξ‖ ^ 2 + ‖η‖ ^ 2) ≤ 4 * (‖ξ‖ ^ 2 + ‖η‖ ^ 2) + 1 := by linarith
          rw [show 4 * (ε / (4 * (‖ξ‖ ^ 2 + ‖η‖ ^ 2) + 1)) * (‖ξ‖ ^ 2 + ‖η‖ ^ 2) =
            ε * (4 * (‖ξ‖ ^ 2 + ‖η‖ ^ 2) / (4 * (‖ξ‖ ^ 2 + ‖η‖ ^ 2) + 1)) by ring]
          exact mul_le_of_le_one_right hε.le ((div_le_one (by positivity)).mpr h1')
        linarith
    linarith

/-- **Core finite-dimensional Jensen–Alexandrov pairing lemma** (`[crandallishii1992]`,
Theorem 3.2 & Lemma A.3/A.4) for any two continuous `C`-semiconvex functions
`w₁, w₂ : MultiState n → ℝ` and any symmetric coupling matrix `A : Matrix (Fin n) (Fin n) ℝ`
whose quadratic form `q(x, y) = ½ ⟪A (x - y), x - y⟫` satisfies
`w₁(x) + w₂(y) - ½ ⟪A (x - y), x - y⟫ ≤ w₁(x*) + w₂(y*) - ½ ⟪A (x* - y*), x* - y*⟫` on a
product closed ball.
Produces sequences `(x_k, y_k) → (x*, y*)` where BOTH `w₁` and `w₂` have exact second-order
Taylor expansions `(p₁_k, M₁_k)` and `(p₂_k, M₂_k)` converging to `(p*, X)` and `(-p*, Z)` with
`p* = A (x* - y*)`, `M₁_k ≥ -C I`, `M₂_k ≥ -C I`, and `matQuad X ξ + matQuad Z η ≤
matQuad A (ξ - η)`. -/
theorem jensen_alexandrov_coupled_pair {n : ℕ} {C r : ℝ} (hC : 0 < C) (hr : 0 < r)
    {w₁ w₂ : MultiState n → ℝ} {xstar ystar : MultiState n}
    {A : Matrix (Fin n) (Fin n) ℝ} (hAs : A.IsSymm) (hA_psd : A.PosSemidef)
    (hw₁_sc : IsSemiconvexOn C (ball xstar r) w₁)
    (hw₁_cont : ContinuousOn w₁ (closedBall xstar r))
    (hw₂_sc : IsSemiconvexOn C (ball ystar r) w₂)
    (hw₂_cont : ContinuousOn w₂ (closedBall ystar r))
    (hmax : ∀ x ∈ closedBall xstar r, ∀ y ∈ closedBall ystar r,
      w₁ x + w₂ y - (1 / 2 : ℝ) * matQuad A (x - y) ≤
        w₁ xstar + w₂ ystar - (1 / 2 : ℝ) * matQuad A (xstar - ystar)) :
    let pstar : MultiState n :=
      (EuclideanSpace.equiv (Fin n) ℝ).symm (A.mulVec (WithLp.ofLp (xstar - ystar)))
    ∃ (X Z : Matrix (Fin n) (Fin n) ℝ) (xs ys : ℕ → MultiState n)
      (p₁s p₂s : ℕ → MultiState n) (M₁s M₂s : ℕ → Matrix (Fin n) (Fin n) ℝ),
      X.IsSymm ∧ Z.IsSymm ∧
      (∀ k, xs k ∈ ball xstar (r / 2)) ∧ (∀ k, ys k ∈ ball ystar (r / 2)) ∧
      Tendsto xs atTop (𝓝 xstar) ∧ Tendsto ys atTop (𝓝 ystar) ∧
      Tendsto p₁s atTop (𝓝 pstar) ∧ Tendsto p₂s atTop (𝓝 (-pstar)) ∧
      (∀ i j, Tendsto (fun k ↦ M₁s k i j) atTop (𝓝 (X i j))) ∧
      (∀ i j, Tendsto (fun k ↦ M₂s k i j) atTop (𝓝 (Z i j))) ∧
      (∀ k, (M₁s k).IsSymm ∧ ∀ ε > 0, ∃ δ > 0, ∀ x, dist x (xs k) < δ →
        |w₁ x - (w₁ (xs k) + ⟪p₁s k, x - xs k⟫_ℝ + (1 / 2 : ℝ) * matQuad (M₁s k) (x - xs k))| ≤
          ε * ‖x - xs k‖ ^ 2) ∧
      (∀ k, (M₂s k).IsSymm ∧ ∀ ε > 0, ∃ δ > 0, ∀ y, dist y (ys k) < δ →
        |w₂ y - (w₂ (ys k) + ⟪p₂s k, y - ys k⟫_ℝ + (1 / 2 : ℝ) * matQuad (M₂s k) (y - ys k))| ≤
          ε * ‖y - ys k‖ ^ 2) ∧
      (∀ ξ η : MultiState n, matQuad X ξ + matQuad Z η ≤ matQuad A (ξ - η)) ∧
      (∀ ξ : MultiState n, -C * ‖ξ‖ ^ 2 ≤ matQuad X ξ) ∧
      (∀ η : MultiState n, -C * ‖η‖ ^ 2 ≤ matQuad Z η) := by
  intro pstar
  -- Linear operator `A_op` corresponding to `A`.
  let A_op : MultiState n → MultiState n := fun v ↦
    (EuclideanSpace.equiv (Fin n) ℝ).symm (A.mulVec (WithLp.ofLp v))
  have hA_inner : ∀ u v : MultiState n, ⟪A_op u, v⟫_ℝ = ∑ i, ∑ j, A i j * u j * v i := fun u v ↦ by
    simp only [A_op, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial,
      euclEquiv_symm_apply, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hA_quad : ∀ v : MultiState n, ⟪A_op v, v⟫_ℝ = matQuad A v := fun v ↦ by
    rw [hA_inner]; rfl
  have hA_symm_ip : ∀ u v : MultiState n, ⟪A_op u, v⟫_ℝ = ⟪u, A_op v⟫_ℝ := fun u v ↦ by
    rw [hA_inner u v, real_inner_comm (A_op v) u, hA_inner v u, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show A j i = A i j from congrFun (congrFun hAs i) j]; ring
  have hA_sub : ∀ u v : MultiState n, A_op (u - v) = A_op u - A_op v := fun u v ↦ by
    ext i; simp [A_op, Matrix.mulVec_sub]
  have hA_add : ∀ u v : MultiState n, A_op (u + v) = A_op u + A_op v := fun u v ↦ by
    ext i; simp [A_op, Matrix.mulVec_add]
  have hA_smul : ∀ (c : ℝ) (u : MultiState n), A_op (c • u) = c • A_op u := fun c u ↦ by
    ext i; simp [A_op, Matrix.mulVec_smul]
  have hA_norm_bd : ∃ L_A : ℝ, 0 ≤ L_A ∧ ∀ v : MultiState n, matQuad A v ≤ L_A * ‖v‖ ^ 2 := by
    let L_A : ℝ := ∑ i : Fin n, ∑ j : Fin n, |A i j|
    refine ⟨L_A, by positivity, fun v ↦ ?_⟩
    simp only [matQuad, L_A, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have hi : |v i| ≤ ‖v‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i
    have hj : |v j| ≤ ‖v‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j
    have h1 : A i j * v j * v i ≤ |A i j| * |v j| * |v i| := by
      have := le_abs_self (A i j * v j * v i)
      rwa [abs_mul, abs_mul] at this
    calc A i j * v j * v i ≤ |A i j| * |v j| * |v i| := h1
      _ ≤ |A i j| * ‖v‖ * ‖v‖ := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hj (abs_nonneg _)) hi (abs_nonneg _)
            (by positivity)
      _ = |A i j| * ‖v‖ ^ 2 := by ring
  obtain ⟨L_A, hLA_nn, hLA_bd⟩ := hA_norm_bd
  have hA_lip : ∃ M_A : ℝ, 0 ≤ M_A ∧ ∀ v : MultiState n, ‖A_op v‖ ≤ M_A * ‖v‖ := by
    let M_A : ℝ := (∑ i : Fin n, ∑ j : Fin n, |A i j|) + 1
    refine ⟨M_A, by positivity, fun v ↦ ?_⟩
    have hsq : ‖A_op v‖ ^ 2 ≤ (M_A * ‖v‖) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hcoord : ∀ i : Fin n, |A_op v i| ≤ (∑ j : Fin n, |A i j|) * ‖v‖ := fun i ↦ by
        simp only [A_op, euclEquiv_symm_apply, Matrix.mulVec, dotProduct]
        calc |∑ j : Fin n, A i j * v j|
            ≤ ∑ j : Fin n, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j : Fin n, |A i j| * |v j| := Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
          _ ≤ ∑ j : Fin n, |A i j| * ‖v‖ := Finset.sum_le_sum fun j _ ↦
              mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v j)
                (abs_nonneg _)
          _ = (∑ j : Fin n, |A i j|) * ‖v‖ := (Finset.sum_mul _ _ _).symm
      calc ∑ i : Fin n, (A_op v i) ^ 2
          = ∑ i : Fin n, |A_op v i| ^ 2 := Finset.sum_congr rfl fun i _ ↦ (sq_abs _).symm
        _ ≤ ∑ i : Fin n, ((∑ j : Fin n, |A i j|) * ‖v‖) ^ 2 := Finset.sum_le_sum fun i _ ↦
            pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
        _ = (∑ i : Fin n, (∑ j : Fin n, |A i j|) ^ 2) * ‖v‖ ^ 2 := by
            simp_rw [mul_pow, ← Finset.sum_mul]
        _ ≤ (∑ i : Fin n, ∑ j : Fin n, |A i j|) ^ 2 * ‖v‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ by positivity
        _ ≤ M_A ^ 2 * ‖v‖ ^ 2 := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) (by dsimp [M_A]; linarith) 2) (sq_nonneg _)
        _ = (M_A * ‖v‖) ^ 2 := (mul_pow _ _ _).symm
    nlinarith [norm_nonneg (A_op v), mul_nonneg (by positivity : 0 ≤ M_A) (norm_nonneg v)]
  obtain ⟨M_A, hMA_nn, hMA_bd⟩ := hA_lip
  have hA_nn : ∀ v : MultiState n, 0 ≤ matQuad A v := fun v ↦ by
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA_psd).2 (WithLp.ofLp v)
    convert h using 1
    simp only [matQuad, Matrix.mulVec, dotProduct, star_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  -- Almost-everywhere twice-differentiability set on `ball xstar (r/2) ×ˢ ball ystar (r/2)`.
  let G₁ : Set (MultiState n) := {x | ∃ (p : MultiState n) (M : Matrix (Fin n) (Fin n) ℝ),
    M.IsSymm ∧ ∀ ε > 0, ∃ δ > 0, ∀ y, dist y x < δ →
      |w₁ y - (w₁ x + ⟪p, y - x⟫_ℝ + (1 / 2 : ℝ) * matQuad M (y - x))| ≤ ε * ‖y - x‖ ^ 2}
  let G₂ : Set (MultiState n) := {y | ∃ (p : MultiState n) (M : Matrix (Fin n) (Fin n) ℝ),
    M.IsSymm ∧ ∀ ε > 0, ∃ δ > 0, ∀ z, dist z y < δ →
      |w₂ z - (w₂ y + ⟪p, z - y⟫_ℝ + (1 / 2 : ℝ) * matQuad M (z - y))| ≤ ε * ‖z - y‖ ^ 2}
  have hN₁ : volume (ball xstar (r / 2) \ G₁) = 0 := by
    have hae := alexandrov_twice_diff_ae hr hw₁_sc (hw₁_cont.mono ball_subset_closedBall)
    rw [ae_iff] at hae
    have hset : ball xstar (r / 2) \ G₁ = {x | ¬ (x ∈ ball xstar (r / 2) → x ∈ G₁)} := by
      ext x; simp [G₁]
    exact hset ▸ hae
  have hN₂ : volume (ball ystar (r / 2) \ G₂) = 0 := by
    have hae := alexandrov_twice_diff_ae hr hw₂_sc (hw₂_cont.mono ball_subset_closedBall)
    rw [ae_iff] at hae
    have hset : ball ystar (r / 2) \ G₂ = {y | ¬ (y ∈ ball ystar (r / 2) → y ∈ G₂)} := by
      ext y; simp [G₂]
    exact hset ▸ hae
  let badPair : Set (MultiState n × MultiState n) :=
    ((ball xstar (r / 2) \ G₁) ×ˢ univ) ∪ (univ ×ˢ (ball ystar (r / 2) \ G₂))
  have hbad_prod : (volume.prod volume) badPair = 0 := by
    have h1 : (volume.prod volume)
        ((ball xstar (r / 2) \ G₁) ×ˢ (univ : Set (MultiState n))) = 0 := by
      rw [Measure.prod_prod, hN₁, zero_mul]
    have h2 : (volume.prod volume)
        ((univ : Set (MultiState n)) ×ˢ (ball ystar (r / 2) \ G₂)) = 0 := by
      rw [Measure.prod_prod, hN₂, mul_zero]
    exact measure_union_null h1 h2
  -- For each `k : ℕ`, apply `jensen_lemma_pos_measure` to the perturbed sum on `ball z* r_k`.
  let zstar : MultiState (n + n) := pairState xstar ystar
  let γ_k : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hγ_pos : ∀ k, 0 < γ_k k := fun k ↦ by dsimp [γ_k]; positivity
  let C_tot : ℕ → ℝ := fun k ↦ C + 2 * L_A + 2 * γ_k k
  have hC_tot_pos : ∀ k, 0 < C_tot k := fun k ↦ by dsimp [C_tot]; positivity
  let r_k : ℕ → ℝ := fun k ↦ min (r / 2) (1 / ((k : ℝ) + 1))
  have hr_k_pos : ∀ k, 0 < r_k k := fun k ↦ lt_min (half_pos hr) (by positivity)
  let δ_k : ℕ → ℝ := fun k ↦ min (γ_k k * r_k k / 8) (C_tot k * r_k k / 16)
  have hδ_k_pos : ∀ k, 0 < δ_k k := fun k ↦ lt_min (by positivity) (by positivity)
  have hpair_ex : ∀ k : ℕ, ∃ (x y : MultiState n) (q : MultiState (n + n))
      (p₁ p₂ : MultiState n) (M₁ M₂ : Matrix (Fin n) (Fin n) ℝ),
      x ∈ ball xstar (r_k k / 4) ∧ y ∈ ball ystar (r_k k / 4) ∧
      ‖q‖ < δ_k k ∧
      M₁.IsSymm ∧ M₂.IsSymm ∧
      (∀ ε > 0, ∃ δ > 0, ∀ x', dist x' x < δ →
        |w₁ x' - (w₁ x + ⟪p₁, x' - x⟫_ℝ + (1 / 2 : ℝ) * matQuad M₁ (x' - x))| ≤
          ε * ‖x' - x‖ ^ 2) ∧
      (∀ ε > 0, ∃ δ > 0, ∀ y', dist y' y < δ →
        |w₂ y' - (w₂ y + ⟪p₂, y' - y⟫_ℝ + (1 / 2 : ℝ) * matQuad M₂ (y' - y))| ≤
          ε * ‖y' - y‖ ^ 2) ∧
      p₁ = fstState q + A_op (x - y) + (2 * γ_k k) • (x - xstar) ∧
      p₂ = sndState q - A_op (x - y) + (2 * γ_k k) • (y - ystar) ∧
      (∀ ξ η : MultiState n, matQuad M₁ ξ + matQuad M₂ η ≤
        matQuad A (ξ - η) + 2 * γ_k k * (‖ξ‖ ^ 2 + ‖η‖ ^ 2)) ∧
      (∀ ξ : MultiState n, -C * ‖ξ‖ ^ 2 ≤ matQuad M₁ ξ) ∧
      (∀ η : MultiState n, -C * ‖η‖ ^ 2 ≤ matQuad M₂ η) := fun k ↦ by
    let φ : MultiState (n + n) → ℝ := fun z ↦
      w₁ (fstState z) + w₂ (sndState z) - (1 / 2 : ℝ) * matQuad A (fstState z - sndState z) -
        γ_k k * ‖z - zstar‖ ^ 2
    have hfst_dist : ∀ z, ‖fstState z - xstar‖ ≤ ‖z - zstar‖ := fun z ↦ by
      have h := norm_sq_pairState (fstState z - xstar) (sndState z - ystar)
      rw [← pairState_sub, pairState_fst_snd] at h
      nlinarith [norm_nonneg (fstState z - xstar), norm_nonneg (z - zstar),
        sq_nonneg ‖sndState z - ystar‖]
    have hsnd_dist : ∀ z, ‖sndState z - ystar‖ ≤ ‖z - zstar‖ := fun z ↦ by
      have h := norm_sq_pairState (fstState z - xstar) (sndState z - ystar)
      rw [← pairState_sub, pairState_fst_snd] at h
      nlinarith [norm_nonneg (sndState z - ystar), norm_nonneg (z - zstar),
        sq_nonneg ‖fstState z - xstar‖]
    have hfst_cont : Continuous (fstState (n := n)) :=
      (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp
        (continuous_pi fun i ↦ (EuclideanSpace.proj (Fin.castAdd n i)).continuous)
    have hsnd_cont : Continuous (sndState (n := n)) :=
      (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp
        (continuous_pi fun i ↦ (EuclideanSpace.proj (Fin.natAdd n i)).continuous)
    have hφ_cont : ContinuousOn φ (closedBall zstar (r_k k)) := by
      have hr_le : r_k k ≤ r := (min_le_left _ _).trans (by linarith)
      have hc1 : ContinuousOn (fun z ↦ w₁ (fstState z)) (closedBall zstar (r_k k)) :=
        hw₁_cont.comp hfst_cont.continuousOn fun z hz ↦ by
          rw [mem_closedBall, dist_eq_norm] at hz ⊢
          exact (hfst_dist z).trans (hz.trans hr_le)
      have hc2 : ContinuousOn (fun z ↦ w₂ (sndState z)) (closedBall zstar (r_k k)) :=
        hw₂_cont.comp hsnd_cont.continuousOn fun z hz ↦ by
          rw [mem_closedBall, dist_eq_norm] at hz ⊢
          exact (hsnd_dist z).trans (hz.trans hr_le)
      have hcA : Continuous (fun z : MultiState (n + n) ↦
          (1 / 2 : ℝ) * matQuad A (fstState z - sndState z)) := by
        refine continuous_const.mul (continuous_finsetSum _ fun i _ ↦
          continuous_finsetSum _ fun j _ ↦ ?_)
        have hproj : ∀ idx : Fin n, Continuous (fun z : MultiState (n + n) ↦
            (fstState z - sndState z) idx) := fun idx ↦
          ((EuclideanSpace.proj idx).continuous.comp hfst_cont).sub
            ((EuclideanSpace.proj idx).continuous.comp hsnd_cont)
        exact (continuous_const.mul (hproj j)).mul (hproj i)
      have hcγ : Continuous (fun z : MultiState (n + n) ↦ γ_k k * ‖z - zstar‖ ^ 2) :=
        continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)
      exact ((hc1.add hc2).sub hcA.continuousOn).sub hcγ.continuousOn
    have hφ_sc : IsSemiconvexOn (C_tot k) (closedBall zstar (r_k k)) φ := by
      have hr_lt : r_k k < r := (min_le_left _ _).trans_lt (by linarith)
      have hconv1 : ConvexOn ℝ (closedBall zstar (r_k k))
          (fun z ↦ w₁ (fstState z) + (C / 2) * ‖fstState z‖ ^ 2) := by
        refine ⟨convex_closedBall zstar (r_k k), fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_⟩
        have h1 : fstState z₁ ∈ ball xstar r := by
          rw [mem_ball, dist_eq_norm]; rw [mem_closedBall, dist_eq_norm] at hz₁
          exact (hfst_dist z₁).trans_lt (hz₁.trans_lt hr_lt)
        have h2 : fstState z₂ ∈ ball xstar r := by
          rw [mem_ball, dist_eq_norm]; rw [mem_closedBall, dist_eq_norm] at hz₂
          exact (hfst_dist z₂).trans_lt (hz₂.trans_lt hr_lt)
        have hlin : fstState (a • z₁ + b • z₂) = a • fstState z₁ + b • fstState z₂ := by
          ext i; simp [fstState]
        change w₁ (fstState (a • z₁ + b • z₂)) + (C / 2) * ‖fstState (a • z₁ + b • z₂)‖ ^ 2 ≤ _
        rw [hlin]; exact hw₁_sc.2 h1 h2 ha hb hab
      have hconv2 : ConvexOn ℝ (closedBall zstar (r_k k))
          (fun z ↦ w₂ (sndState z) + (C / 2) * ‖sndState z‖ ^ 2) := by
        refine ⟨convex_closedBall zstar (r_k k), fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_⟩
        have h1 : sndState z₁ ∈ ball ystar r := by
          rw [mem_ball, dist_eq_norm]; rw [mem_closedBall, dist_eq_norm] at hz₁
          exact (hsnd_dist z₁).trans_lt (hz₁.trans_lt hr_lt)
        have h2 : sndState z₂ ∈ ball ystar r := by
          rw [mem_ball, dist_eq_norm]; rw [mem_closedBall, dist_eq_norm] at hz₂
          exact (hsnd_dist z₂).trans_lt (hz₂.trans_lt hr_lt)
        have hlin : sndState (a • z₁ + b • z₂) = a • sndState z₁ + b • sndState z₂ := by
          ext i; simp [sndState]
        change w₂ (sndState (a • z₁ + b • z₂)) + (C / 2) * ‖sndState (a • z₁ + b • z₂)‖ ^ 2 ≤ _
        rw [hlin]; exact hw₂_sc.2 h1 h2 ha hb hab
      have hconv_rem : ConvexOn ℝ (closedBall zstar (r_k k)) (fun z ↦
          L_A * ‖z‖ ^ 2 - (1 / 2 : ℝ) * matQuad A (fstState z - sndState z)) := by
        refine ⟨convex_closedBall zstar (r_k k), fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
        let d₁ := fstState z₁ - sndState z₁
        let d₂ := fstState z₂ - sndState z₂
        have hlin_d : fstState (a • z₁ + b • z₂) - sndState (a • z₁ + b • z₂) =
            a • d₁ + b • d₂ := by
          ext i; simp [fstState, sndState, d₁, d₂]; ring
        have hq_exp : matQuad A (a • d₁ + b • d₂) =
            a * matQuad A d₁ + b * matQuad A d₂ - a * b * matQuad A (d₁ - d₂) := by
          have ha_eq : a ^ 2 = a - a * b := by nlinarith
          have hb_eq : b ^ 2 = b - a * b := by nlinarith
          have h1 : ∀ u v : MultiState n,
              matQuad A (a • u + b • v) = a ^ 2 * matQuad A u +
                2 * a * b * ⟪A_op u, v⟫_ℝ + b ^ 2 * matQuad A v := fun u v ↦ by
            rw [← hA_quad, hA_add, hA_smul, hA_smul, inner_add_left, inner_add_right,
              inner_add_right, inner_smul_left, inner_smul_left, inner_smul_right,
              inner_smul_right, inner_smul_left, inner_smul_left, inner_smul_right,
              inner_smul_right]
            simp only [RCLike.conj_to_real]
            rw [hA_quad u, hA_quad v, hA_symm_ip v u, real_inner_comm v (A_op u)]
            ring
          have h2 : ∀ u v : MultiState n, matQuad A (u - v) =
              matQuad A u - 2 * ⟪A_op u, v⟫_ℝ + matQuad A v := fun u v ↦ by
            rw [← hA_quad (u - v), hA_sub]
            simp only [inner_sub_left, inner_sub_right]
            rw [hA_quad u, hA_quad v, hA_symm_ip v u, real_inner_comm v (A_op u)]
            ring
          rw [h1 d₁ d₂, h2 d₁ d₂, ha_eq, hb_eq]; ring
        have hn_exp : ‖a • z₁ + b • z₂‖ ^ 2 =
            a * ‖z₁‖ ^ 2 + b * ‖z₂‖ ^ 2 - a * b * ‖z₁ - z₂‖ ^ 2 := by
          have ha_eq : a ^ 2 = a - a * b := by nlinarith
          have hb_eq : b ^ 2 = b - a * b := by nlinarith
          rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
            Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, inner_smul_left, inner_smul_right,
            RCLike.conj_to_real, mul_pow, mul_pow, ha_eq, hb_eq]
          ring
        have hdiff_n : ‖d₁ - d₂‖ ^ 2 ≤ 2 * ‖z₁ - z₂‖ ^ 2 := by
          have heq1 : d₁ - d₂ = fstState (z₁ - z₂) - sndState (z₁ - z₂) := by
            ext i; simp [d₁, d₂, fstState, sndState]; ring
          rw [heq1]
          have h1 := norm_sub_le (fstState (z₁ - z₂)) (sndState (z₁ - z₂))
          have h2 := norm_sq_pairState (fstState (z₁ - z₂)) (sndState (z₁ - z₂))
          rw [pairState_fst_snd] at h2
          set u := ‖fstState (z₁ - z₂)‖
          set v := ‖sndState (z₁ - z₂)‖
          have hsq : ‖fstState (z₁ - z₂) - sndState (z₁ - z₂)‖ ^ 2 ≤ (u + v) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
          nlinarith [sq_nonneg (u - v)]
        have hmain : a * b * (L_A * ‖z₁ - z₂‖ ^ 2 - (1 / 2 : ℝ) * matQuad A (d₁ - d₂)) ≥ 0 :=
          mul_nonneg (mul_nonneg ha hb) (by nlinarith [hLA_bd (d₁ - d₂)])
        dsimp only
        rw [hlin_d, hq_exp, hn_exp]
        simp only [smul_eq_mul]
        linarith
      have hconv_γ : ConvexOn ℝ (closedBall zstar (r_k k))
          (fun z ↦ γ_k k * ‖z‖ ^ 2 - γ_k k * ‖z - zstar‖ ^ 2) := by
        have heq : (fun z : MultiState (n + n) ↦ γ_k k * ‖z‖ ^ 2 - γ_k k * ‖z - zstar‖ ^ 2) =
            fun z ↦ 2 * γ_k k * ⟪z, zstar⟫_ℝ - γ_k k * ‖zstar‖ ^ 2 := by
          ext z; rw [norm_sub_sq_real]; ring
        rw [heq]
        refine ⟨convex_closedBall zstar (r_k k), fun z₁ _ z₂ _ a b _ _ hab ↦ ?_⟩
        simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
        have : γ_k k * ‖zstar‖ ^ 2 = (a + b) * (γ_k k * ‖zstar‖ ^ 2) := by rw [hab, one_mul]
        linarith
      have hsum_eq : (fun z ↦ φ z + (C_tot k / 2) * ‖z‖ ^ 2) =
          fun z ↦ (w₁ (fstState z) + (C / 2) * ‖fstState z‖ ^ 2) +
            (w₂ (sndState z) + (C / 2) * ‖sndState z‖ ^ 2) +
            (L_A * ‖z‖ ^ 2 - (1 / 2 : ℝ) * matQuad A (fstState z - sndState z)) +
            (γ_k k * ‖z‖ ^ 2 - γ_k k * ‖z - zstar‖ ^ 2) := by
        ext z
        have hnz := norm_sq_pairState (fstState z) (sndState z)
        rw [pairState_fst_snd] at hnz
        dsimp only [φ, C_tot]
        rw [hnz]
        ring
      rw [IsSemiconvexOn, hsum_eq]
      exact ((hconv1.add hconv2).add hconv_rem).add hconv_γ
    have hφ_max : ∀ z ∈ closedBall zstar (r_k k), φ z ≤ φ zstar - γ_k k * ‖z - zstar‖ ^ 2 :=
      fun z hz ↦ by
        have hr_le : r_k k ≤ r := (min_le_left _ _).trans (by linarith)
        have h1 : fstState z ∈ closedBall xstar r := by
          rw [mem_closedBall, dist_eq_norm] at hz ⊢
          exact (hfst_dist z).trans (hz.trans hr_le)
        have h2 : sndState z ∈ closedBall ystar r := by
          rw [mem_closedBall, dist_eq_norm] at hz ⊢
          exact (hsnd_dist z).trans (hz.trans hr_le)
        have hm := hmax (fstState z) h1 (sndState z) h2
        dsimp only [φ]
        rw [show fstState zstar = xstar from fstState_pairState xstar ystar,
          show sndState zstar = ystar from sndState_pairState xstar ystar]
        simp only [sub_self, norm_zero, sq, mul_zero, sub_zero]
        linarith
    have hδ_lt : δ_k k < min (γ_k k * r_k k / 4) (C_tot k * r_k k / 8) :=
      lt_min ((min_le_left _ _).trans_lt (by linarith [mul_pos (hγ_pos k) (hr_k_pos k)]))
        ((min_le_right _ _).trans_lt (by linarith [mul_pos (hC_tot_pos k) (hr_k_pos k)]))
    have hpos_K := jensen_lemma_pos_measure (hC_tot_pos k) (hr_k_pos k) (hγ_pos k)
      (hδ_k_pos k) hδ_lt hφ_cont hφ_sc hφ_max
    -- Pick a point `z ∈ upperContactSet φ zstar (r_k k) (δ_k k)` outside `badPair`.
    let ePair := pairStateMeasEquiv n
    have hbadZ0 : volume (ePair '' badPair) = 0 := by
      have hmp := measurePreserving_pairStateMeasEquiv n
      have hpre : ePair.symm ⁻¹' badPair = ePair '' badPair := by
        ext z; constructor
        · intro hz; exact ⟨ePair.symm z, hz, ePair.apply_symm_apply z⟩
        · rintro ⟨p, hp, rfl⟩; simpa using hp
      rw [← hpre, hmp.symm.measure_preimage_emb ePair.symm.measurableEmbedding, hbad_prod]
    let badZ : Set (MultiState (n + n)) := ePair '' badPair
    have hne : (upperContactSet φ zstar (r_k k) (δ_k k) \ badZ).Nonempty := by
      by_contra hempty
      rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hempty
      exact not_lt_of_ge ((measure_mono hempty).trans_eq hbadZ0) hpos_K
    obtain ⟨z, ⟨hz_ball, q, hq_ball, hq_max⟩, hz_good⟩ := hne
    have hpair_eq : ePair (fstState z, sndState z) = z := by
      rw [pairStateMeasEquiv_apply, pairState_fst_snd]
    let x := fstState z
    let y := sndState z
    have hdist_z : ‖z - zstar‖ < r_k k / 4 := by simpa [mem_ball, dist_eq_norm] using hz_ball
    have hx_ball : x ∈ ball xstar (r_k k / 4) := by
      rw [mem_ball, dist_eq_norm]; exact (hfst_dist z).trans_lt hdist_z
    have hy_ball : y ∈ ball ystar (r_k k / 4) := by
      rw [mem_ball, dist_eq_norm]; exact (hsnd_dist z).trans_lt hdist_z
    have hrad_le : r_k k / 4 ≤ r / 2 := by
      linarith [min_le_left (r / 2) (1 / ((k : ℝ) + 1)), hr_k_pos k]
    have hx_G1 : x ∈ G₁ := by
      by_contra hnot
      exact hz_good ⟨(x, y), Or.inl ⟨⟨ball_subset_ball hrad_le hx_ball, hnot⟩, mem_univ _⟩,
        hpair_eq⟩
    have hy_G2 : y ∈ G₂ := by
      by_contra hnot
      exact hz_good ⟨(x, y), Or.inr ⟨mem_univ _, ⟨ball_subset_ball hrad_le hy_ball, hnot⟩⟩,
        hpair_eq⟩
    obtain ⟨p₁, M₁, hM₁s, hM₁_tay⟩ := hx_G1
    obtain ⟨p₂, M₂, hM₂s, hM₂_tay⟩ := hy_G2
    -- First-order optimality of `φ(·) - ⟪q, ·⟫` at `(x, y)`.
    have hq_norm : ‖q‖ < δ_k k := by simpa [mem_ball, dist_zero_right] using hq_ball
    have hq_max_pair : ∀ x' y', pairState x' y' ∈ closedBall (pairState xstar ystar) (r_k k) →
        w₁ x' + w₂ y' - (1 / 2 : ℝ) * matQuad A (x' - y') -
          γ_k k * ‖pairState x' y' - pairState xstar ystar‖ ^ 2 -
            (⟪fstState q, x'⟫_ℝ + ⟪sndState q, y'⟫_ℝ) ≤
        w₁ x + w₂ y - (1 / 2 : ℝ) * matQuad A (x - y) -
          γ_k k * ‖pairState x y - pairState xstar ystar‖ ^ 2 -
            (⟪fstState q, x⟫_ℝ + ⟪sndState q, y⟫_ℝ) := fun x' y' hcb ↦ by
      have hm := hq_max (pairState x' y') hcb
      dsimp only [φ] at hm
      rw [show ⟪q, pairState x' y'⟫_ℝ = ⟪fstState q, x'⟫_ℝ + ⟪sndState q, y'⟫_ℝ by
          rw [← pairState_fst_snd q, inner_pairState, fstState_pairState, sndState_pairState],
        show ⟪q, z⟫_ℝ = ⟪fstState q, x⟫_ℝ + ⟪sndState q, y⟫_ℝ by
          rw [← pairState_fst_snd q, ← pairState_fst_snd z, inner_pairState,
            fstState_pairState, sndState_pairState],
        fstState_pairState, sndState_pairState] at hm
      rwa [show pairState x y = z from pairState_fst_snd z]
    have hdist_pair : ‖pairState x y - pairState xstar ystar‖ < r_k k / 4 := by
      rwa [show pairState x y = z from pairState_fst_snd z]
    have hgrad_1 : p₁ = fstState q + A_op (x - y) + (2 * γ_k k) • (x - xstar) :=
      pair_max_grad_fst hAs hLA_nn (hγ_pos k) (hr_k_pos k) hLA_bd hdist_pair hq_max_pair hM₁_tay
    have hgrad_2 : p₂ = sndState q - A_op (x - y) + (2 * γ_k k) • (y - ystar) := by
      have hswap_dist : ‖pairState y x - pairState ystar xstar‖ < r_k k / 4 := by
        have h1 : ‖pairState y x - pairState ystar xstar‖ ^ 2 =
            ‖pairState x y - pairState xstar ystar‖ ^ 2 := by
          rw [pairState_sub, pairState_sub, norm_sq_pairState, norm_sq_pairState, add_comm]
        rw [show ‖pairState y x - pairState ystar xstar‖ =
            ‖pairState x y - pairState xstar ystar‖ from
          (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1]
        exact hdist_pair
      have hmat_neg : ∀ u : MultiState n, matQuad A (-u) = matQuad A u := fun u ↦ by
        simp only [matQuad, PiLp.neg_apply]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      have hswap_max : ∀ y' x', pairState y' x' ∈ closedBall (pairState ystar xstar) (r_k k) →
          w₂ y' + w₁ x' - (1 / 2 : ℝ) * matQuad A (y' - x') -
            γ_k k * ‖pairState y' x' - pairState ystar xstar‖ ^ 2 -
              (⟪sndState q, y'⟫_ℝ + ⟪fstState q, x'⟫_ℝ) ≤
          w₂ y + w₁ x - (1 / 2 : ℝ) * matQuad A (y - x) -
            γ_k k * ‖pairState y x - pairState ystar xstar‖ ^ 2 -
              (⟪sndState q, y⟫_ℝ + ⟪fstState q, x⟫_ℝ) := fun y' x' hcb ↦ by
        have hcb' : pairState x' y' ∈ closedBall (pairState xstar ystar) (r_k k) := by
          rw [mem_closedBall, dist_eq_norm] at hcb ⊢
          have h1 : ‖pairState x' y' - pairState xstar ystar‖ ^ 2 =
              ‖pairState y' x' - pairState ystar xstar‖ ^ 2 := by
            rw [pairState_sub, pairState_sub, norm_sq_pairState, norm_sq_pairState, add_comm]
          rwa [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1]
        have hm := hq_max_pair x' y' hcb'
        have hn1 : ‖pairState y' x' - pairState ystar xstar‖ ^ 2 =
            ‖pairState x' y' - pairState xstar ystar‖ ^ 2 := by
          rw [pairState_sub, pairState_sub, norm_sq_pairState, norm_sq_pairState, add_comm]
        have hn2 : ‖pairState y x - pairState ystar xstar‖ ^ 2 =
            ‖pairState x y - pairState xstar ystar‖ ^ 2 := by
          rw [pairState_sub, pairState_sub, norm_sq_pairState, norm_sq_pairState, add_comm]
        rw [show y' - x' = -(x' - y') by abel, show y - x = -(x - y) by abel,
          hmat_neg, hmat_neg, hn1, hn2]; linarith
      have hg := pair_max_grad_fst hAs hLA_nn (hγ_pos k) (hr_k_pos k) hLA_bd
        hswap_dist hswap_max hM₂_tay
      have hnegA : (EuclideanSpace.equiv (Fin n) ℝ).symm (A.mulVec (WithLp.ofLp (y - x))) =
          -A_op (x - y) := by
        ext i; simp only [A_op, euclEquiv_symm_apply, PiLp.neg_apply,
          show y - x = -(x - y) by abel, WithLp.ofLp_neg, Matrix.mulVec_neg, Pi.neg_apply]
      rw [hnegA] at hg; rw [hg]; abel
    have hhess_le : ∀ ξ η : MultiState n,
        matQuad M₁ ξ + matQuad M₂ η ≤ matQuad A (ξ - η) + 2 * γ_k k * (‖ξ‖ ^ 2 + ‖η‖ ^ 2) :=
      pair_max_hess_le hAs (hr_k_pos k) hdist_pair hq_max_pair hM₁_tay hM₂_tay hgrad_1 hgrad_2
    have hr_sub : r_k k / 4 < r := by linarith [min_le_left (r / 2) (1 / ((k : ℝ) + 1))]
    have hM₁_lo : ∀ ξ, -C * ‖ξ‖ ^ 2 ≤ matQuad M₁ ξ :=
      matQuad_ge_of_semiconvex_taylor isOpen_ball (convex_ball xstar r)
        (ball_subset_ball hr_sub.le hx_ball) hw₁_sc (hw₁_cont.mono ball_subset_closedBall) hM₁_tay
    have hM₂_lo : ∀ η, -C * ‖η‖ ^ 2 ≤ matQuad M₂ η :=
      matQuad_ge_of_semiconvex_taylor isOpen_ball (convex_ball ystar r)
        (ball_subset_ball hr_sub.le hy_ball) hw₂_sc (hw₂_cont.mono ball_subset_closedBall) hM₂_tay
    exact ⟨x, y, q, p₁, p₂, M₁, M₂, hx_ball, hy_ball, hq_norm, hM₁s, hM₂s, hM₁_tay, hM₂_tay,
      hgrad_1, hgrad_2, hhess_le, hM₁_lo, hM₂_lo⟩
  choose xs ys qs p₁s p₂s M₁s M₂s hxs_b hys_b hqs_n hM₁s hM₂s hM₁_t hM₂_t
    hp₁ hp₂ hhess hM₁_lo hM₂_lo using hpair_ex
  -- Uniform quadratic bounds on `M₁s k` and `M₂s k` for compactness extraction.
  let K_mat : ℝ := max C (L_A + 2)
  have hM₁_bd : ∀ k ξ, |matQuad (M₁s k) ξ| ≤ K_mat * ‖ξ‖ ^ 2 := fun k ξ ↦ by
    rw [abs_le]; refine ⟨?_, ?_⟩
    · nlinarith [hM₁_lo k ξ, le_max_left C (L_A + 2), sq_nonneg ‖ξ‖]
    · have h : matQuad (M₁s k) ξ ≤ matQuad A ξ + 2 * γ_k k * ‖ξ‖ ^ 2 := by
        simpa [matQuad] using hhess k ξ 0
      have hγ1 : γ_k k ≤ 1 := by
        dsimp [γ_k]; exact (div_le_one (by positivity)).mpr (by linarith)
      nlinarith [hLA_bd ξ, le_max_right C (L_A + 2), sq_nonneg ‖ξ‖]
  have hM₂_bd : ∀ k η, |matQuad (M₂s k) η| ≤ K_mat * ‖η‖ ^ 2 := fun k η ↦ by
    rw [abs_le]; refine ⟨?_, ?_⟩
    · nlinarith [hM₂_lo k η, le_max_left C (L_A + 2), sq_nonneg ‖η‖]
    · have h : matQuad (M₂s k) η ≤ matQuad A (-η) + 2 * γ_k k * ‖η‖ ^ 2 := by
        simpa [matQuad] using hhess k 0 η
      have hneg : matQuad A (-η) = matQuad A η := by
        simp only [matQuad, PiLp.neg_apply]; refine Finset.sum_congr rfl fun i _ ↦
          Finset.sum_congr rfl fun j _ ↦ by ring
      have hγ1 : γ_k k ≤ 1 := by
        dsimp [γ_k]; exact (div_le_one (by positivity)).mpr (by linarith)
      nlinarith [hLA_bd η, hneg, le_max_right C (L_A + 2), sq_nonneg ‖η‖]
  obtain ⟨X, φ₁, hXs, hφ₁_mono, hX_tend⟩ := exists_subseq_symm_matrix hM₁s hM₁_bd
  obtain ⟨Z, φ₂, hZs, hφ₂_mono, hZ_tend⟩ := exists_subseq_symm_matrix
    (fun k ↦ hM₂s (φ₁ k)) (fun k ↦ hM₂_bd (φ₁ k))
  let ψ : ℕ → ℕ := φ₁ ∘ φ₂
  have hψ_mono : StrictMono ψ := hφ₁_mono.comp hφ₂_mono
  have hX_t : ∀ i j, Tendsto (fun k ↦ M₁s (ψ k) i j) atTop (𝓝 (X i j)) := fun i j ↦
    (hX_tend i j).comp hφ₂_mono.tendsto_atTop
  have hγ_lim : Tendsto (fun k ↦ γ_k (ψ k)) atTop (𝓝 0) :=
    (tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).comp hψ_mono.tendsto_atTop
  have hx_lim : Tendsto (fun k ↦ xs (ψ k)) atTop (𝓝 xstar) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ by
        have h : ‖xs (ψ k) - xstar‖ < r_k (ψ k) / 4 := by
          simpa [mem_ball, dist_eq_norm] using hxs_b (ψ k)
        exact h.le.trans (div_le_self (hr_k_pos _).le (by norm_num) |>.trans (min_le_right _ _)))
      hγ_lim
  have hy_lim : Tendsto (fun k ↦ ys (ψ k)) atTop (𝓝 ystar) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ by
        have h : ‖ys (ψ k) - ystar‖ < r_k (ψ k) / 4 := by
          simpa [mem_ball, dist_eq_norm] using hys_b (ψ k)
        exact h.le.trans (div_le_self (hr_k_pos _).le (by norm_num) |>.trans (min_le_right _ _)))
      hγ_lim
  have hq_lim : Tendsto (fun k ↦ qs (ψ k)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (hqs_n (ψ k)).le.trans ((min_le_left _ _).trans (by
        have hr_le : r_k (ψ k) ≤ r / 2 := min_le_left _ _
        have hpos : 0 < γ_k (ψ k) := hγ_pos (ψ k)
        exact show γ_k (ψ k) * r_k (ψ k) / 8 ≤ γ_k (ψ k) * (r / 16) by nlinarith)))
      (by simpa [mul_zero] using hγ_lim.mul_const (r / 16))
  have hfst_q : Tendsto (fun k ↦ fstState (qs (ψ k))) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ by
        have h := norm_sq_pairState (fstState (qs (ψ k))) (sndState (qs (ψ k)))
        rw [pairState_fst_snd] at h
        nlinarith [norm_nonneg (fstState (qs (ψ k))), norm_nonneg (qs (ψ k)),
          sq_nonneg ‖sndState (qs (ψ k))‖])
      (show Tendsto (fun k ↦ ‖qs (ψ k)‖) atTop (𝓝 0) by simpa using hq_lim.norm)
  have hsnd_q : Tendsto (fun k ↦ sndState (qs (ψ k))) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ by
        have h := norm_sq_pairState (fstState (qs (ψ k))) (sndState (qs (ψ k)))
        rw [pairState_fst_snd] at h
        nlinarith [norm_nonneg (sndState (qs (ψ k))), norm_nonneg (qs (ψ k)),
          sq_nonneg ‖fstState (qs (ψ k))‖])
      (show Tendsto (fun k ↦ ‖qs (ψ k)‖) atTop (𝓝 0) by simpa using hq_lim.norm)
  have hA_lim : Tendsto (fun k ↦ A_op (xs (ψ k) - ys (ψ k))) atTop (𝓝 pstar) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ by
        change ‖A_op (xs (ψ k) - ys (ψ k)) - A_op (xstar - ystar)‖ ≤ _
        rw [← hA_sub]
        exact hMA_bd _)
      (show Tendsto (fun k ↦ M_A * ‖(xs (ψ k) - ys (ψ k)) - (xstar - ystar)‖) atTop (𝓝 0) by
        have h := ((hx_lim.sub hy_lim).sub (tendsto_const_nhds (x := xstar - ystar))).norm.const_mul
          M_A
        simpa [mul_zero] using h)
  have hp₁_lim : Tendsto (fun k ↦ p₁s (ψ k)) atTop (𝓝 pstar) := by
    have hfun : (fun k ↦ p₁s (ψ k)) = fun k ↦
        fstState (qs (ψ k)) + A_op (xs (ψ k) - ys (ψ k)) +
          (2 * γ_k (ψ k)) • (xs (ψ k) - xstar) := funext fun k ↦ hp₁ (ψ k)
    rw [hfun]
    simpa using (hfst_q.add hA_lim).add
      ((tendsto_const_nhds.mul hγ_lim).smul (hx_lim.sub tendsto_const_nhds))
  have hp₂_lim : Tendsto (fun k ↦ p₂s (ψ k)) atTop (𝓝 (-pstar)) := by
    have hfun : (fun k ↦ p₂s (ψ k)) = fun k ↦
        sndState (qs (ψ k)) - A_op (xs (ψ k) - ys (ψ k)) +
          (2 * γ_k (ψ k)) • (ys (ψ k) - ystar) := funext fun k ↦ hp₂ (ψ k)
    rw [hfun]
    simpa using (hsnd_q.sub hA_lim).add
      ((tendsto_const_nhds.mul hγ_lim).smul (hy_lim.sub tendsto_const_nhds))
  have hXZ_le : ∀ ξ η : MultiState n, matQuad X ξ + matQuad Z η ≤ matQuad A (ξ - η) :=
    fun ξ η ↦ le_of_tendsto_of_tendsto
      ((tendsto_matQuad hX_t ξ).add (tendsto_matQuad hZ_tend η))
      (by simpa using tendsto_const_nhds.add ((tendsto_const_nhds.mul hγ_lim).mul_const
        (‖ξ‖ ^ 2 + ‖η‖ ^ 2)))
      (Eventually.of_forall fun k ↦ hhess (ψ k) ξ η)
  have hX_lo : ∀ ξ : MultiState n, -C * ‖ξ‖ ^ 2 ≤ matQuad X ξ := fun ξ ↦
    ge_of_tendsto (tendsto_matQuad hX_t ξ) (Eventually.of_forall fun k ↦ hM₁_lo (ψ k) ξ)
  have hZ_lo : ∀ η : MultiState n, -C * ‖η‖ ^ 2 ≤ matQuad Z η := fun η ↦
    ge_of_tendsto (tendsto_matQuad hZ_tend η) (Eventually.of_forall fun k ↦ hM₂_lo (ψ k) η)
  refine ⟨X, Z, fun k ↦ xs (ψ k), fun k ↦ ys (ψ k), fun k ↦ p₁s (ψ k), fun k ↦ p₂s (ψ k),
    fun k ↦ M₁s (ψ k), fun k ↦ M₂s (ψ k), hXs, hZs,
    fun k ↦ ball_subset_ball (by linarith [min_le_left (r / 2) (1 / ((ψ k : ℝ) + 1))])
      (hxs_b (ψ k)),
    fun k ↦ ball_subset_ball (by linarith [min_le_left (r / 2) (1 / ((ψ k : ℝ) + 1))])
      (hys_b (ψ k)),
    hx_lim, hy_lim, hp₁_lim, hp₂_lim, hX_t, hZ_tend,
    fun k ↦ ⟨hM₁s (ψ k), hM₁_t (ψ k)⟩, fun k ↦ ⟨hM₂s (ψ k), hM₂_t (ψ k)⟩,
    hXZ_le, hX_lo, hZ_lo⟩

end ProductAlexandrov
end OptimizationDynamics.OptimalControl.Stochastic
