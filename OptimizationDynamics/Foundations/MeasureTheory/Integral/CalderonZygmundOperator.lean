/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.Topology.MetricSpace.Basic
public import
  OptimizationDynamics.Foundations.MeasureTheory.Integral.HardyLittlewoodAndMarcinkiewicz
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Doubling
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import OptimizationDynamics.Meta.Provenance

/-!
# Calderón–Zygmund Decomposition, Hörmander Singular Integrals, and Lipschitz Kernel Criterion

Formalizes Calderón–Zygmund singular integral theory on `ℝ^d` (`Fin d → ℝ` with the `ℓ^∞` sup norm)
for arbitrary real Banach spaces `E, F` and arbitrary dimension `d ≥ 1`:

1. **Dyadic cubes on all of `ℝ^d` (`czCube`, `czCenter`, `czIdx`, `czDilate`)** indexed by
   `ℤ × (Fin d → ℤ)` with side `2^k`, disjointness/nesting, and `a.e.` identity with `ℓ^∞` balls.
2. **Unconditional `d`-D Calderón–Zygmund Decomposition (`calderon_zygmund_decomp`)**:
   for any `d ≥ 1`, any real Banach space `E`, any `f ∈ L¹(ℝ^d; E)`, and any `λ > 0`, constructs a
   countable pairwise-disjoint stopping collection `S`, good part `g`, and bad pieces `b p` with:
   - `λ < ⨍_{Q_p} ‖f‖ ≤ 2^d λ`,
   - `f = g + ∑' p, b p` pointwise and `g = f` off `Ω := ⋃ p, Q_p`,
   - `‖g x‖ ≤ 2^d λ` a.e. (via Mathlib's `IsUnifLocDoublingMeasure.ae_tendsto_average`),
     `∫ ‖g‖ ≤ ∫ ‖f‖`, and `∫ ‖g‖² ≤ 2^d λ ∫ ‖f‖`,
   - `volume Ω ≤ ENNReal.ofReal ((∫ ‖f‖) / λ)`,
   - exact cancellation `∫_{Q_p} b p = 0` and `∑' p, ∫⁻ ‖b p‖ₑ ≤ ENNReal.ofReal (2 * ∫ ‖f‖)`.
3. **Hörmander Singular Integral Weak-(1,1) & Strong-(p,p) Theorem**:
   - `calderon_zygmund_weak_one_one`: explicit weak `(1, 1)` constant `4 A₂² 2^d + c_d^d + 4 B`.
   - `calderon_zygmund_strong_lp`: strong `(p, p)` bound for all `1 < p < 2` via
     `HardyLittlewoodAndMarcinkiewicz.marcinkiewicz_interpolation_eLpNorm`.
   - `calderon_zygmund_strong_lp_dual`: `2 < p < ∞` strong `(p, p)` bound by adjoint duality.
4. **Standard Lipschitz-Kernel ⇒ Hörmander Criterion (`hormander_of_lip_kernel`)**:
   dyadic annulus summation proves `∫_{2 ‖y - y₀‖ ≤ ‖x - y₀‖} ‖K x y - K x y₀‖ ≤ C_K 2^d (2^d - 1)`
   for every `d ≥ 1` and every real normed space `H`.

Background references: [evans2010] and [brezis2011].
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal BigOperators
open OptimizationDynamics.Foundations.MeasureTheory.Integral.HardyLittlewoodAndMarcinkiewicz

namespace OptimizationDynamics.Foundations.MeasureTheory.Integral.CalderonZygmundOperator

section DyadicCubesRd

/-- Half-open dyadic cube of side `2^k` and lattice index `m : Fin d → ℤ` in `Fin d → ℝ`. -/
def czCube {d : ℕ} (k : ℤ) (m : Fin d → ℤ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun i ↦ Ico ((m i : ℝ) * (2 : ℝ) ^ k) (((m i : ℝ) + 1) * (2 : ℝ) ^ k)

/-- Center of the dyadic cube `czCube k m`. -/
def czCenter {d : ℕ} (k : ℤ) (m : Fin d → ℤ) : Fin d → ℝ :=
  fun i ↦ ((m i : ℝ) + 2⁻¹) * (2 : ℝ) ^ k

/-- Lattice index of the unique dyadic cube of scale `k` containing `x`. -/
def czIdx {d : ℕ} (k : ℤ) (x : Fin d → ℝ) : Fin d → ℤ :=
  fun i ↦ ⌊x i / (2 : ℝ) ^ k⌋

/-- Dilated `ℓ^∞` closed ball centered at `czCenter k m` with radius `c * 2^k / 2`. -/
def czDilate {d : ℕ} (c : ℝ) (k : ℤ) (m : Fin d → ℤ) : Set (Fin d → ℝ) :=
  Metric.closedBall (czCenter k m) (c * (2 : ℝ) ^ k / 2)

lemma measurableSet_czCube {d : ℕ} (k : ℤ) (m : Fin d → ℤ) : MeasurableSet (czCube k m) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ico

lemma volume_czCube {d : ℕ} (k : ℤ) (m : Fin d → ℤ) :
    volume (czCube k m) = ENNReal.ofReal (((2 : ℝ) ^ k) ^ d) := by
  have hs : 0 < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
  unfold czCube
  rw [Real.volume_pi_Ico]
  have h1 : ∀ i : Fin d,
      ENNReal.ofReal (((m i : ℝ) + 1) * (2 : ℝ) ^ k - (m i : ℝ) * (2 : ℝ) ^ k) =
        ENNReal.ofReal ((2 : ℝ) ^ k) := fun _ ↦ by congr 1; ring
  simp_rw [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow hs.le]

lemma volume_czCube_pos {d : ℕ} (k : ℤ) (m : Fin d → ℤ) : 0 < volume (czCube k m) := by
  rw [volume_czCube]
  exact ENNReal.ofReal_pos.mpr (pow_pos (zpow_pos (by norm_num) k) d)

lemma volume_czCube_lt_top {d : ℕ} (k : ℤ) (m : Fin d → ℤ) : volume (czCube k m) < ⊤ := by
  rw [volume_czCube]; exact ENNReal.ofReal_lt_top

lemma volume_czDilate {d : ℕ} {c : ℝ} (hc : 0 ≤ c) (k : ℤ) (m : Fin d → ℤ) :
    volume (czDilate c k m) = ENNReal.ofReal (c ^ d) * volume (czCube k m) := by
  have hs : 0 < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
  have hrad : 0 ≤ c * (2 : ℝ) ^ k / 2 := by positivity
  unfold czDilate
  rw [volume_czCube, Real.volume_pi_closedBall _ hrad, Fintype.card_fin,
    ← ENNReal.ofReal_mul (pow_nonneg hc d), ← mul_pow]
  congr 2; ring

lemma mem_czCube_czIdx {d : ℕ} (k : ℤ) (x : Fin d → ℝ) : x ∈ czCube k (czIdx k x) := by
  have hs : 0 < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
  intro i _
  dsimp only [czIdx]
  exact ⟨(le_div_iff₀ hs).mp (Int.floor_le _), (div_lt_iff₀ hs).mp (Int.lt_floor_add_one _)⟩

lemma czIdx_eq_of_mem {d : ℕ} {k : ℤ} {m : Fin d → ℤ} {x : Fin d → ℝ}
    (hx : x ∈ czCube k m) : czIdx k x = m := by
  have hs : 0 < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
  funext i
  have hi := hx i (mem_univ i)
  exact Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hs).mpr hi.1, (div_lt_iff₀ hs).mpr hi.2⟩

lemma czCube_subset_of_le {d : ℕ} {k j : ℤ} (hkj : k ≤ j) {m : Fin d → ℤ} {x : Fin d → ℝ}
    (hx : x ∈ czCube k m) : czCube k m ⊆ czCube j (czIdx j x) := by
  have hs_k : 0 < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
  have hs_j : 0 < (2 : ℝ) ^ j := zpow_pos (by norm_num) j
  lift j - k to ℕ using sub_nonneg.mpr hkj with n hn
  have hscale : (2 : ℝ) ^ j = (2 : ℝ) ^ n * (2 : ℝ) ^ k := by
    rw [show j = (n : ℤ) + k by linarith, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
  intro y hy i _
  have hxi := hx i (mem_univ i)
  have hyi := hy i (mem_univ i)
  set a : ℤ := czIdx j x i
  have ha : (a : ℝ) ≤ x i / (2 : ℝ) ^ j ∧ x i / (2 : ℝ) ^ j < (a : ℝ) + 1 :=
    ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
  have hm_lo : a * (2 : ℤ) ^ n ≤ m i := by
    have hlt : ((a : ℝ) * (2 : ℝ) ^ n) < (m i : ℝ) + 1 := by
      have h1 : (a : ℝ) * (2 : ℝ) ^ j ≤ x i := (le_div_iff₀ hs_j).mp ha.1
      rw [hscale] at h1; nlinarith [hxi.2]
    have hcast : ((a * (2 : ℤ) ^ n : ℤ) : ℝ) < ((m i + 1 : ℤ) : ℝ) := by push_cast; linarith
    exact Int.lt_add_one_iff.mp (by exact_mod_cast hcast)
  have hm_hi : m i + 1 ≤ (a + 1) * (2 : ℤ) ^ n := by
    have hlt : (m i : ℝ) < ((a : ℝ) + 1) * (2 : ℝ) ^ n := by
      have h1 : x i < ((a : ℝ) + 1) * (2 : ℝ) ^ j := (div_lt_iff₀ hs_j).mp ha.2
      rw [hscale] at h1; nlinarith [hxi.1]
    have hcast : ((m i : ℤ) : ℝ) < (((a + 1) * (2 : ℤ) ^ n : ℤ) : ℝ) := by push_cast; linarith
    exact Int.add_one_le_iff.mpr (by exact_mod_cast hcast)
  have hm_lo' : (a : ℝ) * (2 : ℝ) ^ n ≤ (m i : ℝ) := by exact_mod_cast hm_lo
  have hm_hi' : (m i : ℝ) + 1 ≤ ((a : ℝ) + 1) * (2 : ℝ) ^ n := by exact_mod_cast hm_hi
  rw [hscale]; exact ⟨by nlinarith [hyi.1], by nlinarith [hyi.2]⟩

lemma czCube_disjoint_of_ne {d : ℕ} {k : ℤ} {m₁ m₂ : Fin d → ℤ} (hne : m₁ ≠ m₂) :
    Disjoint (czCube k m₁) (czCube k m₂) := by
  rw [Set.disjoint_left]; intro x h1 h2
  exact hne ((czIdx_eq_of_mem h1).symm.trans (czIdx_eq_of_mem h2))

lemma czCenter_mem_czCube {d : ℕ} (k : ℤ) (m : Fin d → ℤ) : czCenter k m ∈ czCube k m := by
  have hs : 0 < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
  intro i _; dsimp only [czCenter]; constructor <;> linarith

lemma norm_sub_czCenter_le {d : ℕ} {k : ℤ} {m : Fin d → ℤ} {x : Fin d → ℝ}
    (hx : x ∈ czCube k m) : ‖x - czCenter k m‖ ≤ (2 : ℝ) ^ k / 2 := by
  have hs : 0 < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have hi := hx i (mem_univ i)
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  dsimp only [czCenter]; constructor <;> linarith [hi.1, hi.2]

lemma czCube_subset_closedBall {d : ℕ} (k : ℤ) (m : Fin d → ℤ) :
    czCube k m ⊆ Metric.closedBall (czCenter k m) ((2 : ℝ) ^ k / 2) :=
  fun _ hx ↦ by rw [Metric.mem_closedBall, dist_eq_norm]; exact norm_sub_czCenter_le hx

lemma czCube_ae_eq_closedBall {d : ℕ} (k : ℤ) (m : Fin d → ℤ) :
    czCube k m =ᵐ[volume] Metric.closedBall (czCenter k m) ((2 : ℝ) ^ k / 2) := by
  have hs : 0 < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
  have hsub := czCube_subset_closedBall k m
  have hvol : volume (czCube k m) =
      volume (Metric.closedBall (czCenter k m) ((2 : ℝ) ^ k / 2)) := by
    rw [volume_czCube, Real.volume_pi_closedBall _ (by positivity), Fintype.card_fin]
    congr 2; ring
  have hdiff : volume (Metric.closedBall (czCenter k m) ((2 : ℝ) ^ k / 2) \ czCube k m) = 0 := by
    rw [measure_sdiff hsub (measurableSet_czCube k m).nullMeasurableSet
      (volume_czCube_lt_top k m).ne, hvol, tsub_self]
  exact ae_eq_set.mpr
    ⟨measure_mono_null (fun x hx ↦ absurd (hsub hx.1) hx.2) measure_empty, hdiff⟩

end DyadicCubesRd

section CalderonZygmundDecomposition

/-- Average of `φ` on the dyadic cube `czCube k m`. -/
private def czAvg {d : ℕ} (k : ℤ) (m : Fin d → ℤ) (φ : (Fin d → ℝ) → ℝ) : ℝ :=
  ⨍ y in czCube k m, φ y

/-- Maximal stopping predicate for the dyadic Calderón–Zygmund decomposition with top scale `k₀`. -/
private def czIsStop {d : ℕ} (k₀ : ℤ) (lam : ℝ) (φ : (Fin d → ℝ) → ℝ)
    (p : ℤ × (Fin d → ℤ)) : Prop :=
  p.1 < k₀ ∧ lam < czAvg p.1 p.2 φ ∧
    ∀ k : ℤ, p.1 < k → k ≤ k₀ → czAvg k (czIdx k (czCenter p.1 p.2)) φ ≤ lam

private lemma norm_setAvg_le {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} (s : Set α) (f : α → E) :
    ‖⨍ y in s, f y ∂μ‖ ≤ ⨍ y in s, ‖f y‖ ∂μ := by
  rw [setAverage_eq, setAverage_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr
    measureReal_nonneg), smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr
    measureReal_nonneg)

private lemma czAvg_eq_div {d : ℕ} (k : ℤ) (m : Fin d → ℤ) (φ : (Fin d → ℝ) → ℝ) :
    czAvg k m φ = (∫ y in czCube k m, φ y) / ((2 : ℝ) ^ k) ^ d := by
  have hs : 0 < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
  unfold czAvg
  rw [setAverage_eq, smul_eq_mul, inv_mul_eq_div, Measure.real, volume_czCube,
    ENNReal.toReal_ofReal (pow_nonneg hs.le d)]

private lemma czAvg_le_parent_mul {d : ℕ} (k : ℤ) (m : Fin d → ℤ) {φ : (Fin d → ℝ) → ℝ}
    (hnn : ∀ x, 0 ≤ φ x) (hint : Integrable φ volume) :
    czAvg k m φ ≤ (2 : ℝ) ^ d * czAvg (k + 1) (czIdx (k + 1) (czCenter k m)) φ := by
  have hs : 0 < (2 : ℝ) ^ k := zpow_pos (by norm_num) k
  have hsub := czCube_subset_of_le (show k ≤ k + 1 by linarith) (czCenter_mem_czCube k m)
  rw [czAvg_eq_div, czAvg_eq_div]
  have hmono : ∫ y in czCube k m, φ y ≤
      ∫ y in czCube (k + 1) (czIdx (k + 1) (czCenter k m)), φ y :=
    setIntegral_mono_set hint.integrableOn (Eventually.of_forall hnn) (Eventually.of_forall hsub)
  have hpow : ((2 : ℝ) ^ (k + 1)) ^ d = (2 : ℝ) ^ d * ((2 : ℝ) ^ k) ^ d := by
    rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0), mul_pow]; ring
  rw [hpow]
  have hp_pos : 0 < ((2 : ℝ) ^ k) ^ d := pow_pos hs d
  have h2d_pos : 0 < (2 : ℝ) ^ d := by positivity
  calc (∫ y in czCube k m, φ y) / ((2 : ℝ) ^ k) ^ d
      ≤ (∫ y in czCube (k + 1) (czIdx (k + 1) (czCenter k m)), φ y) / ((2 : ℝ) ^ k) ^ d :=
        div_le_div_of_nonneg_right hmono hp_pos.le
    _ = (2 : ℝ) ^ d * ((∫ y in czCube (k + 1) (czIdx (k + 1) (czCenter k m)), φ y) /
          ((2 : ℝ) ^ d * ((2 : ℝ) ^ k) ^ d)) := by field_simp [hp_pos.ne', h2d_pos.ne']

private lemma czStop_disjoint {d : ℕ} {k₀ : ℤ} {lam : ℝ} {φ : (Fin d → ℝ) → ℝ}
    {p q : ℤ × (Fin d → ℤ)} (hp : czIsStop k₀ lam φ p) (hq : czIsStop k₀ lam φ q) (hne : p ≠ q) :
    Disjoint (czCube p.1 p.2) (czCube q.1 q.2) := by
  rw [Set.disjoint_left]; intro x hxp hxq
  rcases lt_trichotomy p.1 q.1 with hlt | heq | hgt
  · have hsub := czCube_subset_of_le hlt.le hxp
    have hidx : czIdx q.1 x = q.2 := czIdx_eq_of_mem hxq
    have hidx_c : czIdx q.1 (czCenter p.1 p.2) = q.2 :=
      czIdx_eq_of_mem (hidx ▸ hsub (czCenter_mem_czCube p.1 p.2))
    have hle := hp.2.2 q.1 hlt hq.1.le
    rw [hidx_c] at hle; exact not_lt_of_ge hle hq.2.1
  · have hm : p.2 = q.2 :=
      (czIdx_eq_of_mem hxp).symm.trans (czIdx_eq_of_mem (heq ▸ hxq))
    exact hne (Prod.ext heq hm)
  · have hsub := czCube_subset_of_le hgt.le hxq
    have hidx : czIdx p.1 x = p.2 := czIdx_eq_of_mem hxp
    have hidx_c : czIdx p.1 (czCenter q.1 q.2) = p.2 :=
      czIdx_eq_of_mem (hidx ▸ hsub (czCenter_mem_czCube q.1 q.2))
    have hle := hq.2.2 p.1 hgt hp.1.le
    rw [hidx_c] at hle; exact not_lt_of_ge hle hp.2.1

private lemma cz_lintegral_iUnion {d : ℕ} {S : Set (ℤ × (Fin d → ℤ))} [Countable S]
    (hdisj : ∀ p q : S, p ≠ q → Disjoint (czCube p.1.1 p.1.2) (czCube q.1.1 q.1.2))
    (h : (Fin d → ℝ) → ℝ≥0∞) :
    ∫⁻ x in ⋃ p : S, czCube p.1.1 p.1.2, h x =
      ∑' p : S, ∫⁻ x in czCube p.1.1 p.1.2, h x :=
  MeasureTheory.lintegral_iUnion (μ := volume) (s := fun p : S ↦ czCube p.1.1 p.1.2)
    (fun p ↦ measurableSet_czCube p.1.1 p.1.2) (fun p q hne ↦ hdisj p q hne) h

private lemma czBad_l1_piece_le {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : (Fin d → ℝ) → E} (hf : Integrable f volume) (k : ℤ) (m : Fin d → ℤ) :
    ∫⁻ x, ‖(czCube k m).indicator (fun y ↦ f y - ⨍ z in czCube k m, f z) x‖ₑ ≤
      2 * (∫⁻ x in czCube k m, ‖f x‖ₑ) := by
  have hQm := measurableSet_czCube k m
  let m_p : E := ⨍ z in czCube k m, f z
  have h1 : (fun x ↦ ‖(czCube k m).indicator (fun y ↦ f y - m_p) x‖ₑ) =
      (czCube k m).indicator fun x ↦ ‖f x - m_p‖ₑ := by
    funext x; by_cases hx : x ∈ czCube k m <;> simp [hx]
  rw [h1, lintegral_indicator hQm]
  have hI_Q : ∫⁻ y in czCube k m, ‖f y‖ₑ = ENNReal.ofReal (∫ y in czCube k m, ‖f y‖) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf.norm.integrableOn
      (Eventually.of_forall fun _ ↦ norm_nonneg _)]
    exact lintegral_congr fun y ↦ (ofReal_norm (f y)).symm
  have havg_le : ‖m_p‖ₑ * volume (czCube k m) ≤ ∫⁻ x in czCube k m, ‖f x‖ₑ := by
    have hnorm : ‖m_p‖ ≤ czAvg k m (fun y ↦ ‖f y‖) := norm_setAvg_le _ f
    have hv : (volume (czCube k m)).toReal = ((2 : ℝ) ^ k) ^ d := by
      rw [volume_czCube, ENNReal.toReal_ofReal (pow_nonneg (zpow_pos (by norm_num) _).le d)]
    have hm := mul_le_mul_of_nonneg_right hnorm (ENNReal.toReal_nonneg (a := volume (czCube k m)))
    rw [czAvg_eq_div, hv, div_mul_cancel₀ _ (pow_pos (zpow_pos (by norm_num) k) d).ne'] at hm
    rw [hI_Q, ← ofReal_norm, ← ENNReal.ofReal_toReal (volume_czCube_lt_top k m).ne,
      ← ENNReal.ofReal_mul (norm_nonneg _), hv]
    exact ENNReal.ofReal_le_ofReal hm
  have hsub_le : ∫⁻ x in czCube k m, ‖f x - m_p‖ₑ ≤
      ∫⁻ x in czCube k m, (‖f x‖ₑ + ‖m_p‖ₑ) :=
    lintegral_mono fun x ↦ by simpa [sub_eq_add_neg] using enorm_add_le (f x) (-m_p)
  have hadd_eq : ∫⁻ x in czCube k m, (‖f x‖ₑ + ‖m_p‖ₑ) =
      (∫⁻ x in czCube k m, ‖f x‖ₑ) + ‖m_p‖ₑ * volume (czCube k m) := by
    rw [lintegral_add_left' hf.aestronglyMeasurable.enorm.restrict, setLIntegral_const]
  calc (∫⁻ x in czCube k m, ‖f x - m_p‖ₑ)
      ≤ (∫⁻ x in czCube k m, ‖f x‖ₑ) + ‖m_p‖ₑ * volume (czCube k m) := hsub_le.trans_eq hadd_eq
    _ ≤ (∫⁻ x in czCube k m, ‖f x‖ₑ) + (∫⁻ x in czCube k m, ‖f x‖ₑ) := add_le_add le_rfl havg_le
    _ = 2 * (∫⁻ x in czCube k m, ‖f x‖ₑ) := (two_mul _).symm

/-- **Unconditional `d`-D Calderón–Zygmund Decomposition** (ALL `d ≥ 1`, arbitrary real Banach
space `E`, arbitrary `f ∈ L¹(ℝ^d; E)`, arbitrary `λ > 0`).
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 1.5, Covering and decomposition" (relation := adapted)]
theorem calderon_zygmund_decomp {d : ℕ} (hd : 0 < d) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : (Fin d → ℝ) → E} (hf : Integrable f volume) {lam : ℝ} (hlam : 0 < lam) :
    ∃ (S : Set (ℤ × (Fin d → ℤ))) (g : (Fin d → ℝ) → E)
      (b : S → (Fin d → ℝ) → E),
      S.Countable ∧
      (∀ p q : S, p ≠ q → Disjoint (czCube p.1.1 p.1.2) (czCube q.1.1 q.1.2)) ∧
      (∀ p : S, lam < (⨍ y in czCube p.1.1 p.1.2, ‖f y‖) ∧
        (⨍ y in czCube p.1.1 p.1.2, ‖f y‖) ≤ (2 : ℝ) ^ d * lam) ∧
      (∀ x, x ∉ (⋃ p : S, czCube p.1.1 p.1.2) → g x = f x) ∧
      (∀ x, f x = g x + ∑' p : S, b p x) ∧
      Integrable g volume ∧
      (∀ᵐ x ∂volume, ‖g x‖ ≤ (2 : ℝ) ^ d * lam) ∧
      (∫ x, ‖g x‖ ≤ ∫ x, ‖f x‖) ∧
      (∫ x, ‖g x‖ ^ 2 ≤ (2 : ℝ) ^ d * lam * ∫ x, ‖f x‖) ∧
      volume (⋃ p : S, czCube p.1.1 p.1.2) ≤ ENNReal.ofReal ((∫ x, ‖f x‖) / lam) ∧
      (∀ p : S, Integrable (b p) volume ∧
        (∀ x, x ∉ czCube p.1.1 p.1.2 → b p x = 0) ∧
        (∫ x in czCube p.1.1 p.1.2, b p x = 0)) ∧
      (∑' p : S, ∫⁻ x, ‖b p x‖ₑ ≤ ENNReal.ofReal (2 * ∫ x, ‖f x‖)) := by
  classical
  let φ : (Fin d → ℝ) → ℝ := fun x ↦ ‖f x‖
  have hφ_nn : ∀ x, 0 ≤ φ x := fun _ ↦ norm_nonneg _
  have hφ_int : Integrable φ volume := hf.norm
  obtain ⟨N, hN⟩ := exists_nat_gt ((∫ x, φ x) / lam)
  let k₀ : ℤ := N
  have hk₀_avg : ∀ m : Fin d → ℤ, czAvg k₀ m φ ≤ lam := fun m ↦ by
    rw [czAvg_eq_div]
    have hpow_ge : (N : ℝ) ≤ ((2 : ℝ) ^ k₀) ^ d := by
      have h1 : (N : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast (Nat.lt_two_pow_self (n := N)).le
      have h2 : (2 : ℝ) ^ N ≤ ((2 : ℝ) ^ N) ^ d :=
        le_self_pow₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) hd.ne'
      rw [show (2 : ℝ) ^ k₀ = (2 : ℝ) ^ N from zpow_natCast 2 N]
      exact h1.trans h2
    have hle : ∫ y in czCube k₀ m, φ y ≤ ∫ y, φ y :=
      setIntegral_le_integral hφ_int (Eventually.of_forall hφ_nn)
    have hpos : 0 < ((2 : ℝ) ^ k₀) ^ d := pow_pos (zpow_pos (by norm_num) k₀) d
    rw [div_le_iff₀ hpos]
    exact hle.trans (((div_lt_iff₀ hlam).mp hN).le.trans (by
      rw [mul_comm lam (((2 : ℝ) ^ k₀) ^ d)]
      exact mul_le_mul_of_nonneg_right hpow_ge hlam.le))
  let S : Set (ℤ × (Fin d → ℤ)) := {p | czIsStop k₀ lam φ p}
  have hS_cnt : S.Countable := Set.to_countable S
  have : Countable S := hS_cnt.to_subtype
  have hdisj : ∀ p q : S, p ≠ q → Disjoint (czCube p.1.1 p.1.2) (czCube q.1.1 q.1.2) :=
    fun p q hne ↦ czStop_disjoint p.2 q.2 (fun he ↦ hne (Subtype.ext he))
  have hbounds : ∀ p : S, lam < czAvg p.1.1 p.1.2 φ ∧ czAvg p.1.1 p.1.2 φ ≤ (2 : ℝ) ^ d * lam :=
    fun p ↦ ⟨p.2.2.1, (czAvg_le_parent_mul p.1.1 p.1.2 hφ_nn hφ_int).trans
      (mul_le_mul_of_nonneg_left (p.2.2.2 (p.1.1 + 1) (by linarith) (Int.add_one_le_of_lt p.2.1))
        (by positivity))⟩
  let Ω : Set (Fin d → ℝ) := ⋃ p : S, czCube p.1.1 p.1.2
  have hΩ_m : MeasurableSet Ω := MeasurableSet.iUnion fun p ↦ measurableSet_czCube p.1.1 p.1.2
  let g : (Fin d → ℝ) → E := fun x ↦
    if h : ∃ p : S, x ∈ czCube p.1.1 p.1.2 then ⨍ y in czCube h.choose.1.1 h.choose.1.2, f y
    else f x
  let b : S → (Fin d → ℝ) → E := fun p x ↦
    (czCube p.1.1 p.1.2).indicator (fun y ↦ f y - ⨍ z in czCube p.1.1 p.1.2, f z) x
  have hg_on_Q : ∀ (p : S) {x : Fin d → ℝ}, x ∈ czCube p.1.1 p.1.2 →
      g x = ⨍ y in czCube p.1.1 p.1.2, f y := fun p {x} hx ↦ by
    have hex : ∃ q : S, x ∈ czCube q.1.1 q.1.2 := ⟨p, hx⟩
    have huniq : hex.choose = p := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hex.choose p hne) hex.choose_spec hx
    simp only [g, dite_eq_left hex, huniq]
  have hg_off : ∀ x, x ∉ Ω → g x = f x := fun x hx ↦ by
    have hnot : ¬∃ p : S, x ∈ czCube p.1.1 p.1.2 := fun ⟨p, hp⟩ ↦ hx (mem_iUnion.mpr ⟨p, hp⟩)
    simp only [g, dite_eq_right hnot]
  have hdecomp : ∀ x, f x = g x + ∑' p : S, b p x := fun x ↦ by
    by_cases hx : ∃ p : S, x ∈ czCube p.1.1 p.1.2
    · obtain ⟨p, hxp⟩ := hx
      have htsum : ∑' q : S, b q x = b p x := tsum_eq_single p fun q hne ↦
        Set.indicator_of_notMem (Set.disjoint_left.mp (hdisj p q hne.symm) hxp) _
      rw [htsum, hg_on_Q p hxp]
      dsimp only [b]; rw [Set.indicator_of_mem hxp]; abel
    · have hz : ∀ q : S, b q x = 0 := fun q ↦
        Set.indicator_of_notMem (fun hq ↦ hx ⟨q, hq⟩) _
      have htsum : ∑' q : S, b q x = 0 := by simp [hz]
      rw [htsum, add_zero, hg_off x fun hm ↦ hx (mem_iUnion.mp hm)]
  have hI_f : ∫⁻ y, ‖f y‖ₑ = ENNReal.ofReal (∫ y, φ y) := by
    rw [ofReal_integral_eq_lintegral_ofReal hφ_int (Eventually.of_forall hφ_nn)]
    exact lintegral_congr fun y ↦ (ofReal_norm (f y)).symm
  have hI_Q : ∀ p : S, ∫⁻ y in czCube p.1.1 p.1.2, ‖f y‖ₑ =
      ENNReal.ofReal (∫ y in czCube p.1.1 p.1.2, φ y) := fun p ↦ by
    rw [ofReal_integral_eq_lintegral_ofReal hφ_int.integrableOn (Eventually.of_forall hφ_nn)]
    exact lintegral_congr fun y ↦ (ofReal_norm (f y)).symm
  have hvol_Ω : volume Ω ≤ ENNReal.ofReal ((∫ x, φ x) / lam) := by
    rw [measure_iUnion (fun p q hne ↦ hdisj p q hne)
      (fun p ↦ measurableSet_czCube p.1.1 p.1.2)]
    have hstep : ∀ p : S, volume (czCube p.1.1 p.1.2) ≤
        ENNReal.ofReal lam⁻¹ * ∫⁻ y in czCube p.1.1 p.1.2, ‖f y‖ₑ := fun p ↦ by
      have hlt : lam < czAvg p.1.1 p.1.2 φ := (hbounds p).1
      rw [czAvg_eq_div] at hlt
      have hs_pos : 0 < ((2 : ℝ) ^ p.1.1) ^ d := pow_pos (zpow_pos (by norm_num) p.1.1) d
      have hmul : lam * ((2 : ℝ) ^ p.1.1) ^ d ≤ ∫ y in czCube p.1.1 p.1.2, φ y :=
        ((lt_div_iff₀ hs_pos).mp hlt).le
      have hvol_le : ((2 : ℝ) ^ p.1.1) ^ d ≤ lam⁻¹ * ∫ y in czCube p.1.1 p.1.2, φ y := by
        have := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hlam.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul] at this
      rw [volume_czCube, hI_Q p, ← ENNReal.ofReal_mul (inv_nonneg.mpr hlam.le)]
      exact ENNReal.ofReal_le_ofReal hvol_le
    calc ∑' p : S, volume (czCube p.1.1 p.1.2)
        ≤ ∑' p : S, ENNReal.ofReal lam⁻¹ * ∫⁻ y in czCube p.1.1 p.1.2, ‖f y‖ₑ :=
          ENNReal.tsum_le_tsum hstep
      _ = ENNReal.ofReal lam⁻¹ * ∑' p : S, ∫⁻ y in czCube p.1.1 p.1.2, ‖f y‖ₑ :=
          ENNReal.tsum_mul_left
      _ = ENNReal.ofReal lam⁻¹ * ∫⁻ y in Ω, ‖f y‖ₑ := by
          rw [lintegral_iUnion (fun p ↦ measurableSet_czCube p.1.1 p.1.2)
            (fun p q hne ↦ hdisj p q hne)]
      _ ≤ ENNReal.ofReal lam⁻¹ * ∫⁻ y, ‖f y‖ₑ :=
          mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)
      _ = ENNReal.ofReal ((∫ x, φ x) / lam) := by
          rw [hI_f, ← ENNReal.ofReal_mul (inv_nonneg.mpr hlam.le), div_eq_inv_mul]
  have hg_ae_bdd : ∀ᵐ x ∂volume, ‖g x‖ ≤ (2 : ℝ) ^ d * lam := by
    have hdiff := IsUnifLocDoublingMeasure.ae_tendsto_average
      (μ := (volume : Measure (Fin d → ℝ))) hφ_int.locallyIntegrable 1
    filter_upwards [hdiff] with x hx
    by_cases hxΩ : x ∈ Ω
    · obtain ⟨p, hxp⟩ := mem_iUnion.mp hxΩ
      rw [hg_on_Q p hxp]
      exact (norm_setAvg_le _ f).trans (hbounds p).2
    · rw [hg_off x hxΩ]
      have hno_stop : ∀ n : ℕ, czAvg (k₀ - n) (czIdx (k₀ - n) x) φ ≤ lam := fun n ↦ by
        induction n with
        | zero => simpa using hk₀_avg (czIdx k₀ x)
        | succ m _ =>
          by_contra hgt; push Not at hgt
          let P : Finset ℤ := Finset.Ico (k₀ - (m + 1 : ℕ)) k₀
          let Q : Finset ℤ := P.filter fun k ↦ lam < czAvg k (czIdx k x) φ
          have hQne : Q.Nonempty := ⟨k₀ - (m + 1 : ℕ), Finset.mem_filter.mpr
            ⟨Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩, hgt⟩⟩
          obtain ⟨kmax, hkmax_mem, hkmax_ge⟩ := Q.exists_max_image id hQne
          have hkm := Finset.mem_filter.mp hkmax_mem
          have hkI := Finset.mem_Ico.mp hkm.1
          have hstop : czIsStop k₀ lam φ (kmax, czIdx kmax x) := by
            refine ⟨hkI.2, hkm.2, fun j hkj hjk₀ ↦ ?_⟩
            have hsub := czCube_subset_of_le hkj.le (mem_czCube_czIdx kmax x)
            have hidx_c : czIdx j (czCenter kmax (czIdx kmax x)) = czIdx j x :=
              czIdx_eq_of_mem (hsub (czCenter_mem_czCube kmax (czIdx kmax x)))
            rw [hidx_c]
            rcases hjk₀.eq_or_lt with rfl | hlt
            · exact hk₀_avg (czIdx k₀ x)
            · by_contra hgt_j; push Not at hgt_j
              have hjQ : j ∈ Q := Finset.mem_filter.mpr
                ⟨Finset.mem_Ico.mpr ⟨by linarith, hlt⟩, hgt_j⟩
              exact not_lt_of_ge (hkmax_ge j hjQ) hkj
          exact hxΩ (mem_iUnion.mpr ⟨⟨(kmax, czIdx kmax x), hstop⟩, mem_czCube_czIdx kmax x⟩)
      let w : ℕ → Fin d → ℝ := fun n ↦ czCenter (k₀ - n) (czIdx (k₀ - n) x)
      let δ : ℕ → ℝ := fun n ↦ (2 : ℝ) ^ (k₀ - n) / 2
      have hδ_lim : Tendsto δ atTop (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (Eventually.of_forall fun n ↦ div_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) _)
            (by norm_num : (0 : ℝ) < 2))
        have hrew : δ = fun n ↦ ((2 : ℝ) ^ k₀ / 2) * ((2 : ℝ)⁻¹) ^ n := funext fun n ↦ by
          dsimp [δ, k₀]
          rw [zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast, zpow_natCast,
            div_eq_mul_inv, inv_pow]; ring
        rw [hrew]
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹)
          (by norm_num : (2 : ℝ)⁻¹ < 1)).const_mul ((2 : ℝ) ^ k₀ / 2)
      have hxmem : ∀ᶠ n in atTop, x ∈ Metric.closedBall (w n) (1 * δ n) :=
        Eventually.of_forall fun n ↦ by
          rw [one_mul]; exact czCube_subset_closedBall _ _ (mem_czCube_czIdx (k₀ - n) x)
      have hlim := hx w δ hδ_lim hxmem
      have havg_eq : ∀ n : ℕ, ⨍ y in Metric.closedBall (w n) (δ n), φ y =
          czAvg (k₀ - n) (czIdx (k₀ - n) x) φ := fun n ↦ by
        unfold czAvg
        have hae : czCube (k₀ - n) (czIdx (k₀ - n) x) =ᵐ[volume] Metric.closedBall (w n) (δ n) :=
          czCube_ae_eq_closedBall (k₀ - n) (czIdx (k₀ - n) x)
        rw [setAverage_eq, setAverage_eq, Measure.restrict_congr_set hae.symm,
          Measure.real, Measure.real, measure_congr hae]
      have hle_lam : φ x ≤ lam := le_of_tendsto hlim (Eventually.of_forall fun n ↦ by
        rw [havg_eq n]; exact hno_stop n)
      exact hle_lam.trans (le_mul_of_one_le_left hlam.le (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))
  have hg_aem : AEStronglyMeasurable g volume := by
    let g_good : (Fin d → ℝ) → E := fun x ↦
      if h : ∃ p : S, x ∈ czCube p.1.1 p.1.2 then ⨍ y in czCube h.choose.1.1 h.choose.1.2, f y
      else 0
    have hg_eq : g = Ωᶜ.indicator f + g_good := funext fun x ↦ by
      dsimp only [Pi.add_apply, g, g_good]
      by_cases hx : ∃ p : S, x ∈ czCube p.1.1 p.1.2
      · have hxΩ : x ∈ Ω := mem_iUnion.mpr hx
        have hnc : x ∉ Ωᶜ := fun h ↦ h hxΩ
        rw [Set.indicator_of_notMem hnc, zero_add, dite_eq_left hx, dite_eq_left hx]
      · have hxΩ : x ∈ Ωᶜ := fun hm ↦ hx (mem_iUnion.mp hm)
        rw [Set.indicator_of_mem hxΩ, dite_eq_right hx, dite_eq_right hx, add_zero]
    rw [hg_eq]
    refine (hf.aestronglyMeasurable.indicator hΩ_m.compl).add ?_
    let piece : S → (Fin d → ℝ) → E := fun p ↦
      (czCube p.1.1 p.1.2).indicator fun _ ↦ ⨍ y in czCube p.1.1 p.1.2, f y
    let : Encodable S := Encodable.ofCountable S
    let en : ℕ → Option S := Encodable.decode
    let Fset : ℕ → Finset S := fun n ↦
      (Finset.range n).biUnion fun i ↦ match en i with | some p => {p} | none => ∅
    have hg_lim : ∀ x : Fin d → ℝ,
        Tendsto (fun n ↦ ∑ p ∈ Fset n, piece p x) atTop (𝓝 (g_good x)) := fun x ↦ by
      by_cases hx : ∃ p : S, x ∈ czCube p.1.1 p.1.2
      · have ⟨p, hxp⟩ := hx
        have huniq : hx.choose = p := by
          by_contra hne
          exact Set.disjoint_left.mp (hdisj hx.choose p hne) hx.choose_spec hxp
        have hg_val : g_good x = ⨍ y in czCube p.1.1 p.1.2, f y := by
          dsimp only [g_good]; rw [dite_eq_left hx, huniq]
        rw [hg_val]
        refine tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr
          ⟨Encodable.encode p + 1, fun n hn ↦ ?_⟩)
        have hmem : p ∈ Fset n := Finset.mem_biUnion.mpr
          ⟨Encodable.encode p, Finset.mem_range.mpr (by omega), by
            dsimp only [en]; rw [Encodable.encodek p]; simp⟩
        dsimp only
        rw [Finset.sum_eq_single p
          (fun q _ hne ↦ by
            dsimp only [piece]
            exact Set.indicator_of_notMem (Set.disjoint_left.mp (hdisj p q hne.symm) hxp) _)
          (fun hp ↦ absurd hmem hp)]
        dsimp only [piece]
        exact (Set.indicator_of_mem hxp
          (fun _ : Fin d → ℝ ↦ ⨍ y in czCube p.1.1 p.1.2, f y)).symm
      · have hg_val : g_good x = 0 := by dsimp only [g_good]; rw [dite_eq_right hx]
        rw [hg_val]
        have hz : ∀ n, ∑ p ∈ Fset n, piece p x = 0 := fun n ↦
          Finset.sum_eq_zero fun q _ ↦ Set.indicator_of_notMem (fun hq ↦ hx ⟨q, hq⟩) _
        simp [hz]
    have hsum_sm : ∀ n, StronglyMeasurable (fun x ↦ ∑ p ∈ Fset n, piece p x) := fun n ↦
      Finset.stronglyMeasurable_fun_sum _ fun p _ ↦
        stronglyMeasurable_const.indicator (measurableSet_czCube p.1.1 p.1.2)
    exact (stronglyMeasurable_of_tendsto atTop hsum_sm (tendsto_pi_nhds.mpr hg_lim)
      ).aestronglyMeasurable
  have hg_l1_enorm : ∫⁻ x, ‖g x‖ₑ ≤ ∫⁻ x, ‖f x‖ₑ := by
    rw [← lintegral_add_compl (fun x ↦ ‖g x‖ₑ) hΩ_m, ← lintegral_add_compl (fun x ↦ ‖f x‖ₑ) hΩ_m]
    refine add_le_add ?_ (le_of_eq (setLIntegral_congr_fun hΩ_m.compl fun x hx ↦ by
      rw [hg_off x hx]))
    rw [lintegral_iUnion (fun p ↦ measurableSet_czCube p.1.1 p.1.2)
      (fun p q hne ↦ hdisj p q hne),
      cz_lintegral_iUnion hdisj (fun x ↦ ‖f x‖ₑ)]
    refine ENNReal.tsum_le_tsum fun p ↦ ?_
    rw [setLIntegral_congr_fun (measurableSet_czCube p.1.1 p.1.2) fun x hx ↦ by
      rw [hg_on_Q p hx], setLIntegral_const, hI_Q p]
    have hnorm : ‖⨍ y in czCube p.1.1 p.1.2, f y‖ ≤ czAvg p.1.1 p.1.2 φ := norm_setAvg_le _ f
    have hv : (volume (czCube p.1.1 p.1.2)).toReal = ((2 : ℝ) ^ p.1.1) ^ d := by
      rw [volume_czCube, ENNReal.toReal_ofReal (pow_nonneg (zpow_pos (by norm_num) _).le d)]
    have hmul : ‖⨍ y in czCube p.1.1 p.1.2, f y‖ * ((2 : ℝ) ^ p.1.1) ^ d ≤
        ∫ y in czCube p.1.1 p.1.2, φ y := by
      have hm := mul_le_mul_of_nonneg_right hnorm
        (ENNReal.toReal_nonneg (a := volume (czCube p.1.1 p.1.2)))
      rw [czAvg_eq_div, hv, div_mul_cancel₀ _ (pow_pos (zpow_pos (by norm_num) p.1.1) d).ne'] at hm
      exact hm
    rw [← ofReal_norm, ← ENNReal.ofReal_toReal (volume_czCube_lt_top p.1.1 p.1.2).ne,
      ← ENNReal.ofReal_mul (norm_nonneg _), hv]
    exact ENNReal.ofReal_le_ofReal hmul
  have hg_int : Integrable g volume := ⟨hg_aem, lt_of_le_of_lt hg_l1_enorm hf.hasFiniteIntegral⟩
  have hg_l1 : ∫ x, ‖g x‖ ≤ ∫ x, φ x := by
    have hL : ENNReal.ofReal (∫ x, ‖g x‖) = ∫⁻ x, ‖g x‖ₑ := by
      rw [ofReal_integral_eq_lintegral_ofReal hg_int.norm
        (Eventually.of_forall fun _ ↦ norm_nonneg _)]
      exact lintegral_congr fun x ↦ ofReal_norm (g x)
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hφ_nn)).mp
      (hL.symm ▸ hI_f.symm ▸ hg_l1_enorm)
  have hg_l2 : ∫ x, ‖g x‖ ^ 2 ≤ (2 : ℝ) ^ d * lam * ∫ x, φ x := by
    have hg_sq_int : Integrable (fun x ↦ ‖g x‖ ^ 2) volume :=
      Integrable.mono' (hg_int.norm.const_mul ((2 : ℝ) ^ d * lam)) (hg_aem.norm.pow 2)
        (hg_ae_bdd.mono fun x hx ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), sq]
          exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))
    calc ∫ x, ‖g x‖ ^ 2
        ≤ ∫ x, ((2 : ℝ) ^ d * lam) * ‖g x‖ :=
          integral_mono_ae hg_sq_int (hg_int.norm.const_mul _)
            (hg_ae_bdd.mono fun x hx ↦ by
              dsimp only; rw [sq]; exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))
      _ = (2 : ℝ) ^ d * lam * ∫ x, ‖g x‖ := integral_const_mul _ _
      _ ≤ (2 : ℝ) ^ d * lam * ∫ x, φ x := mul_le_mul_of_nonneg_left hg_l1 (by positivity)
  have hb_props : ∀ p : S, Integrable (b p) volume ∧
      (∀ x, x ∉ czCube p.1.1 p.1.2 → b p x = 0) ∧
      (∫ x in czCube p.1.1 p.1.2, b p x = 0) := fun p ↦ by
    have hQm := measurableSet_czCube p.1.1 p.1.2
    have hQfin : volume (czCube p.1.1 p.1.2) < ⊤ := volume_czCube_lt_top p.1.1 p.1.2
    have hci : IntegrableOn (fun _ : Fin d → ℝ ↦ ⨍ z in czCube p.1.1 p.1.2, f z)
        (czCube p.1.1 p.1.2) volume := integrableOn_const (hs := hQfin.ne)
    refine ⟨(hf.integrableOn.sub hci).integrable_indicator hQm,
      fun x hx ↦ Set.indicator_of_notMem hx _, ?_⟩
    have heq : ∫ x in czCube p.1.1 p.1.2, b p x =
        ∫ x in czCube p.1.1 p.1.2, (f x - ⨍ z in czCube p.1.1 p.1.2, f z) :=
      setIntegral_congr_fun hQm fun x hx ↦ Set.indicator_of_mem hx _
    have hnz : volume.real (czCube p.1.1 p.1.2) ≠ 0 := by
      rw [Measure.real, ENNReal.toReal_ne_zero]
      exact ⟨(volume_czCube_pos p.1.1 p.1.2).ne', hQfin.ne⟩
    rw [heq, integral_sub hf.integrableOn hci, setIntegral_const, setAverage_eq,
      smul_smul, mul_inv_cancel₀ hnz, one_smul, sub_self]
  have hb_l1 : ∑' p : S, ∫⁻ x, ‖b p x‖ₑ ≤ ENNReal.ofReal (2 * ∫ x, φ x) := by
    have hsum1 : (∑' p : S, ∫⁻ x, ‖b p x‖ₑ) ≤
        ∑' p : S, 2 * (∫⁻ x in czCube p.1.1 p.1.2, ‖f x‖ₑ) :=
      ENNReal.tsum_le_tsum fun p ↦ czBad_l1_piece_le hf p.1.1 p.1.2
    have hU : ∫⁻ x in Ω, ‖f x‖ₑ = ∑' p : S, ∫⁻ x in czCube p.1.1 p.1.2, ‖f x‖ₑ :=
      cz_lintegral_iUnion hdisj (fun x ↦ ‖f x‖ₑ)
    have hsum2 : (∑' p : S, 2 * (∫⁻ x in czCube p.1.1 p.1.2, ‖f x‖ₑ)) =
        2 * (∫⁻ x in Ω, ‖f x‖ₑ) := by
      rw [ENNReal.tsum_mul_left, hU]
    calc (∑' p : S, ∫⁻ x, ‖b p x‖ₑ)
        ≤ 2 * (∫⁻ x in Ω, ‖f x‖ₑ) := hsum1.trans_eq hsum2
      _ ≤ 2 * (∫⁻ x, ‖f x‖ₑ) := mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)
      _ = ENNReal.ofReal (2 * ∫ x, φ x) := by
          rw [hI_f, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
  exact ⟨S, g, b, hS_cnt, hdisj, hbounds, hg_off, hdecomp, hg_int, hg_ae_bdd, hg_l1, hg_l2,
    hvol_Ω, hb_props, hb_l1⟩

end CalderonZygmundDecomposition

section CalderonZygmundOperator

/-- Explicit weak-`(1, 1)` Calderón–Zygmund constant `4 A₂² 2^d + c_d^d + 4 B`. -/
def czWeakConst (d : ℕ) (c_d A₂ B : ℝ) : ℝ :=
  4 * A₂ ^ 2 * (2 : ℝ) ^ d + c_d ^ d + 4 * B

lemma czWeakConst_nonneg (d : ℕ) {c_d A₂ B : ℝ} (hc : 0 ≤ c_d) (hB : 0 ≤ B) :
    0 ≤ czWeakConst d c_d A₂ B := by
  unfold czWeakConst; positivity

/-- **Calderón–Zygmund Weak `(1, 1)` Singular Integral Theorem (Hörmander Condition)**:
for ALL `d ≥ 1`, arbitrary real Banach spaces `E, F`, dilation factor `c_d ≥ 1`, `L²`-bound `A₂`,
and kernel `K : ℝ^d → ℝ^d → H` satisfying the weakest Hörmander integral condition.
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Theorem 4.13 (Riesz–Thorin / interpolation)" (relation := adapted)]
theorem calderon_zygmund_weak_one_one {d : ℕ} (hd : 0 < d) {E F H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H]
    {T : ((Fin d → ℝ) → E) → ((Fin d → ℝ) → F)}
    {K : (Fin d → ℝ) → (Fin d → ℝ) → H}
    {c_d A₂ B : ℝ} (hc : 1 ≤ c_d) (_hA₂ : 0 ≤ A₂) (hB : 0 ≤ B)
    (hT_meas : ∀ g, Integrable g volume → AEStronglyMeasurable (T g) volume)
    (hT_l2 : ∀ g, Integrable g volume →
      ∫⁻ x, ‖T g x‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (A₂ ^ 2) * ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ))
    (hHorm : ∀ y y₀ : Fin d → ℝ,
      ∫⁻ x in {x | c_d * ‖y - y₀‖ ≤ ‖x - y₀‖}, ‖K x y - K x y₀‖ₑ ≤ ENNReal.ofReal B)
    (hK_meas : Measurable (Function.uncurry K))
    {f : (Fin d → ℝ) → E} (hf : Integrable f volume)
    (hT_split : ∀ (S : Set (ℤ × (Fin d → ℤ))) (g : (Fin d → ℝ) → E)
      (b : S → (Fin d → ℝ) → E),
      S.Countable →
      (∀ x, f x = g x + ∑' p : S, b p x) →
      (∀ p : S, Integrable (b p) volume ∧ (∀ x, x ∉ czCube p.1.1 p.1.2 → b p x = 0) ∧
        (∫ x in czCube p.1.1 p.1.2, b p x = 0)) →
      ∀ᵐ x ∂volume, x ∉ (⋃ p : S, czDilate c_d p.1.1 p.1.2) →
        ‖T f x‖ₑ ≤ ‖T g x‖ₑ +
          ∑' p : S, ∫⁻ y in czCube p.1.1 p.1.2,
            ‖K x y - K x (czCenter p.1.1 p.1.2)‖ₑ * ‖b p y‖ₑ)
    {lam : ℝ} (hlam : 0 < lam) :
    ENNReal.ofReal lam * volume {x | ENNReal.ofReal lam < ‖T f x‖ₑ} ≤
      ENNReal.ofReal (czWeakConst d c_d A₂ B) * ∫⁻ x, ‖f x‖ₑ := by
  obtain ⟨S, g, b, hS_cnt, hdisj, _, _, hdecomp, hg_int, hg_ae_bdd, _, hg_l2, hvol_Ω, hb_p,
    hb_l1⟩ := calderon_zygmund_decomp hd hf hlam
  have : Countable S := hS_cnt.to_subtype
  let Ωs : Set (Fin d → ℝ) := ⋃ p : S, czDilate c_d p.1.1 p.1.2
  have hΩs_m : MeasurableSet Ωs := MeasurableSet.iUnion fun _ ↦ measurableSet_closedBall
  let badEst : (Fin d → ℝ) → ℝ≥0∞ := fun x ↦
    ∑' p : S, ∫⁻ y in czCube p.1.1 p.1.2, ‖K x y - K x (czCenter p.1.1 p.1.2)‖ₑ * ‖b p y‖ₑ
  have hsplit := hT_split S g b hS_cnt hdecomp hb_p
  have hcover : volume {x | ENNReal.ofReal lam < ‖T f x‖ₑ} ≤
      volume Ωs +
      volume {x | ENNReal.ofReal (lam / 2) < ‖T g x‖ₑ} +
      volume {x ∈ Ωsᶜ | ENNReal.ofReal (lam / 2) < badEst x} := by
    calc volume {x | ENNReal.ofReal lam < ‖T f x‖ₑ}
        ≤ volume (Ωs ∪ ({x | ENNReal.ofReal (lam / 2) < ‖T g x‖ₑ} ∪
            {x ∈ Ωsᶜ | ENNReal.ofReal (lam / 2) < badEst x})) :=
          measure_mono_ae (hsplit.mono fun x hsp hx ↦ by
            by_cases hΩx : x ∈ Ωs
            · exact Or.inl hΩx
            · refine Or.inr ?_
              have hle := hsp hΩx
              by_contra hnot
              simp only [mem_union, mem_ofPred_eq, mem_compl_iff, not_or, not_and, not_lt] at hnot
              have hsum : ENNReal.ofReal (lam / 2) + ENNReal.ofReal (lam / 2) =
                  ENNReal.ofReal lam := by
                rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
              exact not_lt_of_ge (hle.trans ((add_le_add hnot.1 (hnot.2 hΩx)).trans_eq hsum)) hx)
      _ ≤ volume Ωs + volume ({x | ENNReal.ofReal (lam / 2) < ‖T g x‖ₑ} ∪
            {x ∈ Ωsᶜ | ENNReal.ofReal (lam / 2) < badEst x}) := measure_union_le _ _
      _ ≤ _ := by rw [add_assoc]; exact add_le_add le_rfl (measure_union_le _ _)
  have hI_f : ENNReal.ofReal (∫ x, ‖f x‖) = ∫⁻ x, ‖f x‖ₑ := by
    rw [ofReal_integral_eq_lintegral_ofReal hf.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)]
    exact lintegral_congr fun x ↦ ofReal_norm (f x)
  have h1_Ωs : ENNReal.ofReal lam * volume Ωs ≤ ENNReal.ofReal (c_d ^ d) * ∫⁻ x, ‖f x‖ₑ := by
    have hvol_s : volume Ωs ≤ ENNReal.ofReal (c_d ^ d) * volume (⋃ p : S, czCube p.1.1 p.1.2) := by
      rw [measure_iUnion hdisj (fun p ↦ measurableSet_czCube p.1.1 p.1.2)]
      calc volume (⋃ p : S, czDilate c_d p.1.1 p.1.2)
          ≤ ∑' p : S, volume (czDilate c_d p.1.1 p.1.2) := measure_iUnion_le _
        _ = ∑' p : S, ENNReal.ofReal (c_d ^ d) * volume (czCube p.1.1 p.1.2) := by
            congr 1; funext p; exact volume_czDilate (by linarith) p.1.1 p.1.2
        _ = ENNReal.ofReal (c_d ^ d) * ∑' p : S, volume (czCube p.1.1 p.1.2) :=
            ENNReal.tsum_mul_left
    calc ENNReal.ofReal lam * volume Ωs
        ≤ ENNReal.ofReal lam * (ENNReal.ofReal (c_d ^ d) * ENNReal.ofReal ((∫ x, ‖f x‖) / lam)) :=
          mul_le_mul' le_rfl (hvol_s.trans (mul_le_mul' le_rfl hvol_Ω))
      _ = ENNReal.ofReal (c_d ^ d) * ENNReal.ofReal (lam * ((∫ x, ‖f x‖) / lam)) := by
          rw [← mul_assoc, mul_comm (ENNReal.ofReal lam), mul_assoc, ← ENNReal.ofReal_mul hlam.le]
      _ = ENNReal.ofReal (c_d ^ d) * ∫⁻ x, ‖f x‖ₑ := by
          rw [mul_div_cancel₀ _ hlam.ne', hI_f]
  have h2_g : ENNReal.ofReal lam * volume {x | ENNReal.ofReal (lam / 2) < ‖T g x‖ₑ} ≤
      ENNReal.ofReal (4 * A₂ ^ 2 * (2 : ℝ) ^ d) * ∫⁻ x, ‖f x‖ₑ := by
    have hTgm : AEMeasurable (fun x ↦ ‖T g x‖ₑ) volume := (hT_meas g hg_int).enorm
    let ψ : (Fin d → ℝ) → ℝ≥0∞ := hTgm.mk _
    have hψm : Measurable ψ := hTgm.measurable_mk
    have hψ_ae : ψ =ᵐ[volume] fun x ↦ ‖T g x‖ₑ := hTgm.ae_eq_mk.symm
    have hcheb : ENNReal.ofReal ((lam / 2) ^ 2) *
        volume {x | ENNReal.ofReal (lam / 2) < ‖T g x‖ₑ} ≤ ∫⁻ x, ‖T g x‖ₑ ^ (2 : ℝ) := by
      have hsq : ENNReal.ofReal ((lam / 2) ^ 2) = (ENNReal.ofReal (lam / 2)) ^ (2 : ℝ) := by
        have := ENNReal.ofReal_rpow_of_nonneg (x := lam / 2) (by linarith)
          (by norm_num : (0 : ℝ) ≤ 2)
        rw [Real.rpow_two] at this; exact this.symm
      have hset : ({x | ENNReal.ofReal (lam / 2) < ‖T g x‖ₑ} : Set _) =ᵐ[volume]
          {x | ENNReal.ofReal (lam / 2) < ψ x} := by
        filter_upwards [hψ_ae] with x hx; exact propext (by simp [hx])
      rw [hsq, measure_congr hset]
      calc (ENNReal.ofReal (lam / 2)) ^ (2 : ℝ) * volume {x | ENNReal.ofReal (lam / 2) < ψ x}
          = ∫⁻ _ in {x | ENNReal.ofReal (lam / 2) < ψ x},
              (ENNReal.ofReal (lam / 2)) ^ (2 : ℝ) := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ x in {x | ENNReal.ofReal (lam / 2) < ψ x}, ψ x ^ (2 : ℝ) :=
            setLIntegral_mono' (measurableSet_lt measurable_const hψm)
              fun _ hx ↦ ENNReal.rpow_le_rpow hx.le (by norm_num)
        _ ≤ ∫⁻ x, ψ x ^ (2 : ℝ) := setLIntegral_le_lintegral _ _
        _ = ∫⁻ x, ‖T g x‖ₑ ^ (2 : ℝ) := lintegral_congr_ae (hψ_ae.mono fun x hx ↦ by
            dsimp only; rw [hx])
    have hg_sq_eq : ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) = ENNReal.ofReal (∫ x, ‖g x‖ ^ 2) := by
      have hg_sq_int : Integrable (fun x ↦ ‖g x‖ ^ 2) volume :=
        Integrable.mono' (hg_int.norm.const_mul ((2 : ℝ) ^ d * lam))
          (hg_int.aestronglyMeasurable.norm.pow 2)
          (hg_ae_bdd.mono fun x hx ↦ by
            rw [Real.norm_of_nonneg (sq_nonneg _), sq]
            exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))
      rw [ofReal_integral_eq_lintegral_ofReal hg_sq_int (Eventually.of_forall fun _ ↦ sq_nonneg _)]
      exact lintegral_congr fun x ↦ by
        have h1 := ENNReal.ofReal_rpow_of_nonneg (norm_nonneg (g x)) (by norm_num : (0 : ℝ) ≤ 2)
        rw [Real.rpow_two, ofReal_norm] at h1
        exact h1
    have hmul := mul_le_mul' (le_refl (ENNReal.ofReal (4 / lam))) (hcheb.trans (hT_l2 g hg_int))
    have hL : ENNReal.ofReal (4 / lam) * ENNReal.ofReal ((lam / 2) ^ 2) = ENNReal.ofReal lam := by
      rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; field_simp [hlam.ne']; norm_num
    rw [← mul_assoc, hL, hg_sq_eq] at hmul
    have hg_l2_e : ENNReal.ofReal (∫ x, ‖g x‖ ^ 2) ≤
        ENNReal.ofReal ((2 : ℝ) ^ d * lam * ∫ x, ‖f x‖) := ENNReal.ofReal_le_ofReal hg_l2
    calc ENNReal.ofReal lam * volume {x | ENNReal.ofReal (lam / 2) < ‖T g x‖ₑ}
        ≤ ENNReal.ofReal (4 / lam) *
            (ENNReal.ofReal (A₂ ^ 2) * ENNReal.ofReal ((2 : ℝ) ^ d * lam * ∫ x, ‖f x‖)) :=
          hmul.trans (mul_le_mul' le_rfl (mul_le_mul' le_rfl hg_l2_e))
      _ = ENNReal.ofReal (4 * A₂ ^ 2 * (2 : ℝ) ^ d) * ∫⁻ x, ‖f x‖ₑ := by
          rw [← hI_f, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp [hlam.ne']
  have h3_b : ENNReal.ofReal lam * volume {x ∈ Ωsᶜ | ENNReal.ofReal (lam / 2) < badEst x} ≤
      ENNReal.ofReal (4 * B) * ∫⁻ x, ‖f x‖ₑ := by
    let F_p : S → (Fin d → ℝ) → ℝ≥0∞ := fun p x ↦
      ∫⁻ y in czCube p.1.1 p.1.2,
        ‖K x y - K x (czCenter p.1.1 p.1.2)‖ₑ *
          ((hb_p p).1.aestronglyMeasurable.enorm.mk _) y
    have hFp_m : ∀ p : S, Measurable (F_p p) := fun p ↦
      (((hK_meas.sub (hK_meas.comp (measurable_fst.prodMk measurable_const))).enorm).mul
        ((hb_p p).1.aestronglyMeasurable.enorm.measurable_mk.comp measurable_snd)
        ).lintegral_prod_right'
    let badM : (Fin d → ℝ) → ℝ≥0∞ := fun x ↦ ∑' p : S, F_p p x
    have hbm_meas : Measurable badM := Measurable.tsum hFp_m
    have hbad_eq : badEst = badM := funext fun x ↦ tsum_congr fun p ↦
      lintegral_congr_ae ((ae_restrict_of_ae (hb_p p).1.aestronglyMeasurable.enorm.ae_eq_mk).mono
        fun y hy ↦ by
          have hy' : ‖b p y‖ₑ = ((hb_p p).1.aestronglyMeasurable.enorm.mk _) y := hy
          dsimp only; rw [hy'])
    have hmk : ENNReal.ofReal (lam / 2) *
        volume {x ∈ Ωsᶜ | ENNReal.ofReal (lam / 2) < badEst x} ≤
        ∫⁻ x in Ωsᶜ, badEst x := by
      rw [hbad_eq]
      calc ENNReal.ofReal (lam / 2) *
            volume {x ∈ Ωsᶜ | ENNReal.ofReal (lam / 2) < badM x}
          = ∫⁻ _ in {x ∈ Ωsᶜ | ENNReal.ofReal (lam / 2) < badM x}, ENNReal.ofReal (lam / 2) :=
            (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ x in {x ∈ Ωsᶜ | ENNReal.ofReal (lam / 2) < badM x}, badM x :=
            setLIntegral_mono' (hΩs_m.compl.inter (measurableSet_lt measurable_const hbm_meas))
              fun _ hx ↦ hx.2.le
        _ ≤ ∫⁻ x in Ωsᶜ, badM x := lintegral_mono_set fun _ hx ↦ hx.1
    have hton : ∫⁻ x in Ωsᶜ, badEst x ≤ ENNReal.ofReal B * ∑' p : S, ∫⁻ y, ‖b p y‖ₑ := by
      rw [hbad_eq]
      have hts := lintegral_tsum (μ := volume.restrict Ωsᶜ) (f := F_p)
        (fun p ↦ (hFp_m p).aemeasurable)
      change ∫⁻ x in Ωsᶜ, ∑' p : S, F_p p x ≤ _
      rw [hts]
      calc ∑' p : S, ∫⁻ x in Ωsᶜ,
              ∫⁻ y in czCube p.1.1 p.1.2, ‖K x y - K x (czCenter p.1.1 p.1.2)‖ₑ *
                ((hb_p p).1.aestronglyMeasurable.enorm.mk _) y
          ≤ ∑' p : S, ENNReal.ofReal B * ∫⁻ y, ‖b p y‖ₑ := by
            refine ENNReal.tsum_le_tsum fun p ↦ ?_
            have hpm : Measurable (Function.uncurry fun x y ↦
                ‖K x y - K x (czCenter p.1.1 p.1.2)‖ₑ *
                  ((hb_p p).1.aestronglyMeasurable.enorm.mk _) y) :=
              ((hK_meas.sub (hK_meas.comp (measurable_fst.prodMk measurable_const))).enorm).mul
                ((hb_p p).1.aestronglyMeasurable.enorm.measurable_mk.comp measurable_snd)
            rw [lintegral_lintegral_swap hpm.aemeasurable]
            calc ∫⁻ y in czCube p.1.1 p.1.2,
                    ∫⁻ x in Ωsᶜ, ‖K x y - K x (czCenter p.1.1 p.1.2)‖ₑ *
                      ((hb_p p).1.aestronglyMeasurable.enorm.mk _) y
                ≤ ∫⁻ y in czCube p.1.1 p.1.2, ENNReal.ofReal B *
                    ((hb_p p).1.aestronglyMeasurable.enorm.mk _) y := by
                  refine setLIntegral_mono' (measurableSet_czCube p.1.1 p.1.2) fun y hy ↦ ?_
                  have hkm : Measurable (fun x ↦ ‖K x y - K x (czCenter p.1.1 p.1.2)‖ₑ) :=
                    ((hK_meas.comp (measurable_id.prodMk measurable_const)).sub
                      (hK_meas.comp (measurable_id.prodMk measurable_const))).enorm
                  rw [lintegral_mul_const _ hkm]
                  refine mul_le_mul' ?_ le_rfl
                  have hsub : Ωsᶜ ⊆
                      {x | c_d * ‖y - czCenter p.1.1 p.1.2‖ ≤ ‖x - czCenter p.1.1 p.1.2‖} :=
                    fun x hx ↦ by
                      have hnot : x ∉ czDilate c_d p.1.1 p.1.2 :=
                        fun hm ↦ hx (mem_iUnion.mpr ⟨p, hm⟩)
                      rw [czDilate, Metric.mem_closedBall, dist_eq_norm, not_le] at hnot
                      have hrad := norm_sub_czCenter_le hy
                      calc c_d * ‖y - czCenter p.1.1 p.1.2‖
                          ≤ c_d * ((2 : ℝ) ^ p.1.1 / 2) :=
                            mul_le_mul_of_nonneg_left hrad (by linarith)
                        _ = c_d * (2 : ℝ) ^ p.1.1 / 2 := by ring
                        _ ≤ ‖x - czCenter p.1.1 p.1.2‖ := hnot.le
                  exact (lintegral_mono_set hsub).trans (hHorm y (czCenter p.1.1 p.1.2))
              _ = ENNReal.ofReal B * ∫⁻ y in czCube p.1.1 p.1.2, ‖b p y‖ₑ := by
                  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                  congr 1
                  exact lintegral_congr_ae (ae_restrict_of_ae
                    (hb_p p).1.aestronglyMeasurable.enorm.ae_eq_mk.symm)
              _ ≤ ENNReal.ofReal B * ∫⁻ y, ‖b p y‖ₑ :=
                  mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)
        _ = ENNReal.ofReal B * ∑' p : S, ∫⁻ y, ‖b p y‖ₑ := ENNReal.tsum_mul_left
    have hmul := mul_le_mul' (le_refl (2 : ℝ≥0∞))
      (hmk.trans (hton.trans (mul_le_mul' le_rfl hb_l1)))
    have h2l : (2 : ℝ≥0∞) * ENNReal.ofReal (lam / 2) = ENNReal.ofReal lam := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; ring
    rw [← mul_assoc, h2l] at hmul
    refine hmul.trans_eq ?_
    rw [← hI_f, ← mul_assoc, ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hsum_le : ENNReal.ofReal lam * volume {x | ENNReal.ofReal lam < ‖T f x‖ₑ} ≤
      ENNReal.ofReal (c_d ^ d) * (∫⁻ x, ‖f x‖ₑ) +
      ENNReal.ofReal (4 * A₂ ^ 2 * (2 : ℝ) ^ d) * (∫⁻ x, ‖f x‖ₑ) +
      ENNReal.ofReal (4 * B) * (∫⁻ x, ‖f x‖ₑ) := by
    calc ENNReal.ofReal lam * volume {x | ENNReal.ofReal lam < ‖T f x‖ₑ}
        ≤ ENNReal.ofReal lam * (volume Ωs + volume {x | ENNReal.ofReal (lam / 2) < ‖T g x‖ₑ} +
            volume {x ∈ Ωsᶜ | ENNReal.ofReal (lam / 2) < badEst x}) :=
          mul_le_mul' le_rfl hcover
      _ = ENNReal.ofReal lam * volume Ωs +
            ENNReal.ofReal lam * volume {x | ENNReal.ofReal (lam / 2) < ‖T g x‖ₑ} +
            ENNReal.ofReal lam * volume {x ∈ Ωsᶜ | ENNReal.ofReal (lam / 2) < badEst x} := by
          rw [mul_add, mul_add]
      _ ≤ _ := add_le_add (add_le_add h1_Ωs h2_g) h3_b
  refine hsum_le.trans_eq ?_
  rw [← add_mul, ← add_mul,
    ← ENNReal.ofReal_add (pow_nonneg (by linarith) d) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 2; unfold czWeakConst; ring

/-- **Calderón–Zygmund Strong `(p, p)` Singular Integral Theorem (`∀ 1 < p < 2`)**:
chains weak `(1, 1)` and `L²`-boundedness straight into `marcinkiewicz_interpolation_eLpNorm`.
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Theorem 4.13 (Riesz–Thorin / interpolation)" (relation := adapted)]
theorem calderon_zygmund_strong_lp {d : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F]
    {T : ((Fin d → ℝ) → E) → ((Fin d → ℝ) → F)}
    {p C₁ A₂ : ℝ} (hp1 : 1 < p) (hp2 : p < 2) (hC₁ : 0 ≤ C₁) (hA₂ : 0 ≤ A₂)
    (hT_meas : ∀ f, AEStronglyMeasurable f volume → AEStronglyMeasurable (T f) volume)
    (hT_sub : ∀ f g, AEStronglyMeasurable f volume → AEStronglyMeasurable g volume →
      ∀ᵐ x ∂volume, ‖T (f + g) x‖ₑ ≤ ‖T f x‖ₑ + ‖T g x‖ₑ)
    (hT_wk1 : ∀ f, AEStronglyMeasurable f volume → ∀ t : ℝ, 0 < t →
      ENNReal.ofReal t * volume {x | ENNReal.ofReal t < ‖T f x‖ₑ} ≤
        ENNReal.ofReal C₁ * ∫⁻ x, ‖f x‖ₑ)
    (hT_l2 : ∀ f, AEStronglyMeasurable f volume →
      ∫⁻ x, ‖T f x‖ₑ ^ (2 : ℝ) ≤ ENNReal.ofReal (A₂ ^ 2) * ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ))
    {f : (Fin d → ℝ) → E} (hf : AEStronglyMeasurable f volume) :
    eLpNorm (T f) (ENNReal.ofReal p) volume ≤
      ENNReal.ofReal (2 * (p / (p - 1) + p / (2 - p)) ^ (1 / p) *
        C₁ ^ ((2 - p) / p) * A₂ ^ (2 * (p - 1) / p)) *
        eLpNorm f (ENNReal.ofReal p) volume := by
  have hT_wk2 : ∀ g, AEStronglyMeasurable g volume → ∀ t : ℝ, 0 < t →
      ENNReal.ofReal (t ^ (2 : ℝ)) * volume {x | ENNReal.ofReal t < ‖T g x‖ₑ} ≤
        ENNReal.ofReal (A₂ ^ (2 : ℝ)) * ∫⁻ x, ‖g x‖ₑ ^ (2 : ℝ) := fun g hg t ht ↦ by
    have hsq : ENNReal.ofReal (t ^ (2 : ℝ)) = (ENNReal.ofReal t) ^ (2 : ℝ) :=
      (ENNReal.ofReal_rpow_of_nonneg ht.le (by norm_num : (0 : ℝ) ≤ 2)).symm
    rw [hsq]
    have hcheb : (ENNReal.ofReal t) ^ (2 : ℝ) * volume {x | ENNReal.ofReal t < ‖T g x‖ₑ} ≤
        ∫⁻ x, ‖T g x‖ₑ ^ (2 : ℝ) := by
      let φ := (hT_meas g hg).enorm.mk _
      have hφm : Measurable φ := (hT_meas g hg).enorm.measurable_mk
      have hφ_ae : φ =ᵐ[volume] fun x ↦ ‖T g x‖ₑ := (hT_meas g hg).enorm.ae_eq_mk.symm
      have hset : ({x | ENNReal.ofReal t < ‖T g x‖ₑ} : Set _) =ᵐ[volume]
          {x | ENNReal.ofReal t < φ x} := by
        filter_upwards [hφ_ae] with x hx; exact propext (by simp [hx])
      rw [measure_congr hset]
      calc (ENNReal.ofReal t) ^ (2 : ℝ) * volume {x | ENNReal.ofReal t < φ x}
          = ∫⁻ _ in {x | ENNReal.ofReal t < φ x}, (ENNReal.ofReal t) ^ (2 : ℝ) :=
            (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ x in {x | ENNReal.ofReal t < φ x}, φ x ^ (2 : ℝ) :=
            setLIntegral_mono' (measurableSet_lt measurable_const hφm)
              fun _ hx ↦ ENNReal.rpow_le_rpow hx.le (by norm_num)
        _ ≤ ∫⁻ x, φ x ^ (2 : ℝ) := setLIntegral_le_lintegral _ _
        _ = ∫⁻ x, ‖T g x‖ₑ ^ (2 : ℝ) := lintegral_congr_ae (hφ_ae.mono fun x hx ↦ by
            dsimp only; rw [hx])
    exact hcheb.trans (by simpa [Real.rpow_two] using hT_l2 g hg)
  have h := marcinkiewicz_interpolation_eLpNorm (p₀ := 1) (p := p) (p₁ := 2) (C₀ := C₁) (C₁ := A₂)
    one_pos hp1 hp2 hC₁ hA₂ hT_meas hT_sub
    (fun g hg t ht ↦ by simpa [Real.rpow_one] using hT_wk1 g hg t ht)
    hT_wk2 hf
  have he1 : 1 * (2 - p) / (p * (2 - 1)) = (2 - p) / p := by ring
  have he2 : 2 * (p - 1) / (p * (2 - 1)) = 2 * (p - 1) / p := by ring
  rwa [he1, he2] at h

/-- **Dual Strong `(p, p)` Theorem (`∀ 2 < p < ∞`)**: if `T*` is bounded on `L^q` (`1/p + 1/q = 1`)
and `eLpNorm (T f) p` satisfies duality against `L^q`, then `‖T f‖_p ≤ C_q ‖f‖_p`.
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Theorem 4.13 (Riesz–Thorin / interpolation)" (relation := adapted)]
theorem calderon_zygmund_strong_lp_dual {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {T Tadj : (α → ℝ) → (α → ℝ)} {p q C_q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hpq : p.HolderConjugate q) (hCq : 0 ≤ C_q)
    (hadj_meas : ∀ g, AEStronglyMeasurable g μ → AEStronglyMeasurable (Tadj g) μ)
    (hadj_bd : ∀ g, AEStronglyMeasurable g μ →
      eLpNorm (Tadj g) (ENNReal.ofReal q) μ ≤ ENNReal.ofReal C_q * eLpNorm g (ENNReal.ofReal q) μ)
    (hpair : ∀ f g, Integrable (fun x ↦ T f x * g x) μ → Integrable (fun x ↦ f x * Tadj g x) μ →
      ∫ x, T f x * g x ∂μ = ∫ x, f x * Tadj g x ∂μ)
    (hdual : ∀ f, AEStronglyMeasurable f μ →
      (∀ g, AEStronglyMeasurable g μ → eLpNorm g (ENNReal.ofReal q) μ ≤ 1 →
        Integrable (fun x ↦ T f x * g x) μ → Integrable (fun x ↦ f x * Tadj g x) μ →
        ENNReal.ofReal |∫ x, T f x * g x ∂μ| ≤
          ENNReal.ofReal C_q * eLpNorm f (ENNReal.ofReal p) μ) →
      eLpNorm (T f) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal C_q * eLpNorm f (ENNReal.ofReal p) μ)
    {f : α → ℝ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm (T f) (ENNReal.ofReal p) μ ≤ ENNReal.ofReal C_q * eLpNorm f (ENNReal.ofReal p) μ := by
  have _ := hp; have _ := hq; have _ := hCq
  refine hdual f hf fun g hg hg1 hi1 hi2 ↦ ?_
  rw [hpair f g hi1 hi2]
  have hf_int_e : ENNReal.ofReal |∫ x, f x * Tadj g x ∂μ| ≤ ∫⁻ x, ‖f x * Tadj g x‖ₑ ∂μ := by
    rw [← Real.norm_eq_abs]
    calc ENNReal.ofReal ‖∫ x, f x * Tadj g x ∂μ‖
        ≤ ENNReal.ofReal (∫ x, ‖f x * Tadj g x‖ ∂μ) :=
          ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)
      _ = ∫⁻ x, ‖f x * Tadj g x‖ₑ ∂μ := by
          rw [ofReal_integral_eq_lintegral_ofReal hi2.norm
            (Eventually.of_forall fun _ ↦ norm_nonneg _)]
          exact lintegral_congr fun x ↦ ofReal_norm _
  have hH : ∫⁻ x, ‖f x‖ₑ * ‖Tadj g x‖ₑ ∂μ ≤
      eLpNorm f (ENNReal.ofReal p) μ * eLpNorm (Tadj g) (ENNReal.ofReal q) μ := by
    have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hpq.pos).ne'
    have hq_ne0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hpq.symm.pos).ne'
    calc ∫⁻ x, ‖f x‖ₑ * ‖Tadj g x‖ₑ ∂μ
        ≤ (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (1 / p) * (∫⁻ x, ‖Tadj g x‖ₑ ^ q ∂μ) ^ (1 / q) :=
          ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq hf.enorm (hadj_meas g hg).enorm
      _ = eLpNorm f (ENNReal.ofReal p) μ * eLpNorm (Tadj g) (ENNReal.ofReal q) μ := by
          rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne0 ENNReal.ofReal_ne_top hf,
            ENNReal.toReal_ofReal hpq.pos.le,
            eLpNorm_eq_lintegral_rpow_enorm_toReal hq_ne0 ENNReal.ofReal_ne_top (hadj_meas g hg),
            ENNReal.toReal_ofReal hpq.symm.pos.le]
  calc ENNReal.ofReal |∫ x, f x * Tadj g x ∂μ|
      ≤ ∫⁻ x, ‖f x‖ₑ * ‖Tadj g x‖ₑ ∂μ := by simpa [enorm_mul] using hf_int_e
    _ ≤ eLpNorm f (ENNReal.ofReal p) μ * eLpNorm (Tadj g) (ENNReal.ofReal q) μ := hH
    _ ≤ eLpNorm f (ENNReal.ofReal p) μ * (ENNReal.ofReal C_q * eLpNorm g (ENNReal.ofReal q) μ) :=
        mul_le_mul' le_rfl (hadj_bd g hg)
    _ ≤ eLpNorm f (ENNReal.ofReal p) μ * (ENNReal.ofReal C_q * 1) :=
        mul_le_mul' le_rfl (mul_le_mul' le_rfl hg1)
    _ = ENNReal.ofReal C_q * eLpNorm f (ENNReal.ofReal p) μ := by rw [mul_one, mul_comm]

end CalderonZygmundOperator

section LipschitzKernelCriterion

/-- **Standard Lipschitz-Kernel ⇒ Hörmander Criterion (`∀ d ≥ 1`)** via dyadic annulus summation:
if `‖K x y - K x y₀‖ ≤ C_K * ‖y - y₀‖ / ‖x - y₀‖ ^ (d + 1)` on `{x | 2 ‖y - y₀‖ ≤ ‖x - y₀‖}`,
then `∫⁻ x in {x | 2 ‖y - y₀‖ ≤ ‖x - y₀‖}, ‖K x y - K x y₀‖ₑ ≤`
`ENNReal.ofReal (C_K * 2^d * (2^d - 1))`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 1.5, Covering and decomposition" (relation := adapted)]
theorem hormander_of_lip_kernel {d : ℕ} (hd : 0 < d) {H : Type*} [NormedAddCommGroup H]
    {K : (Fin d → ℝ) → (Fin d → ℝ) → H} {C_K : ℝ} (hCK : 0 ≤ C_K)
    (hlip : ∀ y y₀ x : Fin d → ℝ, 2 * ‖y - y₀‖ ≤ ‖x - y₀‖ →
      ‖K x y - K x y₀‖ ≤ C_K * ‖y - y₀‖ / ‖x - y₀‖ ^ (d + 1))
    (y y₀ : Fin d → ℝ) :
    ∫⁻ x in {x : Fin d → ℝ | 2 * ‖y - y₀‖ ≤ ‖x - y₀‖}, ‖K x y - K x y₀‖ₑ ≤
      ENNReal.ofReal (C_K * (2 : ℝ) ^ d * ((2 : ℝ) ^ d - 1)) := by
  by_cases heq : y = y₀
  · simp [heq]
  set r : ℝ := ‖y - y₀‖
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
  let A : ℕ → Set (Fin d → ℝ) := fun k ↦
    {x | (2 : ℝ) ^ (k + 1) * r ≤ ‖x - y₀‖ ∧ ‖x - y₀‖ < (2 : ℝ) ^ (k + 2) * r}
  have hAm : ∀ k, MeasurableSet (A k) := fun k ↦
    (measurableSet_le measurable_const (continuous_id.sub continuous_const).norm.measurable).inter
      (measurableSet_lt (continuous_id.sub continuous_const).norm.measurable measurable_const)
  have hcov : {x : Fin d → ℝ | 2 * r ≤ ‖x - y₀‖} ⊆ ⋃ k : ℕ, A k := fun x hx ↦ by
    have hx_pos : 0 < ‖x - y₀‖ / r := div_pos (by linarith [mem_ofPred_eq.mp hx]) hr
    have hge2 : 2 ≤ ‖x - y₀‖ / r := (le_div_iff₀ hr).mpr (mem_ofPred_eq.mp hx)
    have hlog_nn : 0 ≤ Real.log (‖x - y₀‖ / r) / Real.log 2 :=
      div_nonneg (Real.log_nonneg (by linarith)) (Real.log_pos (by norm_num)).le
    let k : ℕ := ⌊Real.log (‖x - y₀‖ / r) / Real.log 2⌋₊ - 1
    have hfl_ge : 1 ≤ ⌊Real.log (‖x - y₀‖ / r) / Real.log 2⌋₊ := by
      refine Nat.one_le_iff_ne_zero.mpr ?_
      rw [ne_eq, Nat.floor_eq_zero]; push Not
      rw [le_div_iff₀ (Real.log_pos (by norm_num)), one_mul]
      exact Real.log_le_log (by norm_num) hge2
    have hlog_lo : ((k + 1 : ℕ) : ℝ) ≤ Real.log (‖x - y₀‖ / r) / Real.log 2 := by
      have hk1 : k + 1 = ⌊Real.log (‖x - y₀‖ / r) / Real.log 2⌋₊ := Nat.sub_add_cancel hfl_ge
      rw [hk1]; exact Nat.floor_le hlog_nn
    have hlog_hi : Real.log (‖x - y₀‖ / r) / Real.log 2 < ((k + 2 : ℕ) : ℝ) := by
      have hk2 : k + 2 = ⌊Real.log (‖x - y₀‖ / r) / Real.log 2⌋₊ + 1 := by omega
      rw [hk2]; push_cast; exact Nat.lt_floor_add_one _
    refine mem_iUnion.mpr ⟨k, ?_, ?_⟩
    · rw [← le_div_iff₀ hr]
      have h1 := (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mp hlog_lo
      have h2 := Real.exp_le_exp.mpr h1
      rw [Real.exp_log hx_pos, show ((k + 1 : ℕ) : ℝ) * Real.log 2 =
        Real.log ((2 : ℝ) ^ (k + 1)) by rw [Real.log_pow],
        Real.exp_log (by positivity)] at h2
      exact h2
    · rw [← div_lt_iff₀ hr]
      have h1 := (div_lt_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mp hlog_hi
      have h2 := Real.exp_lt_exp.mpr h1
      rw [Real.exp_log hx_pos, show ((k + 2 : ℕ) : ℝ) * Real.log 2 =
        Real.log ((2 : ℝ) ^ (k + 2)) by rw [Real.log_pow],
        Real.exp_log (by positivity)] at h2
      exact h2
  have hvol_A : ∀ k : ℕ, volume (A k) ≤
      ENNReal.ofReal ((2 : ℝ) ^ ((k + 2) * d) * ((2 : ℝ) ^ d - 1) * r ^ d) := fun k ↦ by
    have hsub_ball : A k ⊆ Metric.ball y₀ ((2 : ℝ) ^ (k + 2) * r) \
        Metric.ball y₀ ((2 : ℝ) ^ (k + 1) * r) := fun x hx ↦
      ⟨by rw [Metric.mem_ball, dist_eq_norm]; exact hx.2,
       by rw [Metric.mem_ball, dist_eq_norm]; exact not_lt_of_ge hx.1⟩
    have hball_sub : Metric.ball y₀ ((2 : ℝ) ^ (k + 1) * r) ⊆
        Metric.ball y₀ ((2 : ℝ) ^ (k + 2) * r) :=
      Metric.ball_subset_ball (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)) hr.le)
    calc volume (A k)
        ≤ volume (Metric.ball y₀ ((2 : ℝ) ^ (k + 2) * r) \
            Metric.ball y₀ ((2 : ℝ) ^ (k + 1) * r)) := measure_mono hsub_ball
      _ = volume (Metric.ball y₀ ((2 : ℝ) ^ (k + 2) * r)) -
            volume (Metric.ball y₀ ((2 : ℝ) ^ (k + 1) * r)) :=
          measure_sdiff hball_sub measurableSet_ball.nullMeasurableSet
            (by rw [Real.volume_pi_ball _ (by positivity)]; exact ENNReal.ofReal_ne_top)
      _ = ENNReal.ofReal ((2 * ((2 : ℝ) ^ (k + 2) * r)) ^ d) -
            ENNReal.ofReal ((2 * ((2 : ℝ) ^ (k + 1) * r)) ^ d) := by
          rw [Real.volume_pi_ball _ (by positivity), Real.volume_pi_ball _ (by positivity),
            Fintype.card_fin]
      _ = ENNReal.ofReal ((2 * ((2 : ℝ) ^ (k + 2) * r)) ^ d -
            (2 * ((2 : ℝ) ^ (k + 1) * r)) ^ d) := (ENNReal.ofReal_sub _ (by positivity)).symm
      _ = ENNReal.ofReal ((2 : ℝ) ^ ((k + 2) * d) * ((2 : ℝ) ^ d - 1) * r ^ d) := by
          congr 1
          rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
          have h1 : (2 : ℝ) ^ ((k + 2) * d) = (2 : ℝ) ^ d * (2 : ℝ) ^ ((k + 1) * d) := by
            rw [← pow_add]; congr 1; ring
          rw [h1]; ring
  have hterm : ∀ k : ℕ, ∫⁻ x in A k, ‖K x y - K x y₀‖ₑ ≤
      ENNReal.ofReal (C_K * (2 : ℝ) ^ (d - 1) * ((2 : ℝ) ^ d - 1) * ((2 : ℝ)⁻¹) ^ k) := fun k ↦ by
    have hpt : ∀ x ∈ A k, ‖K x y - K x y₀‖ₑ ≤
        ENNReal.ofReal (C_K * r / ((2 : ℝ) ^ (k + 1) * r) ^ (d + 1)) := fun x hx ↦ by
      have hge2 : 2 * r ≤ ‖x - y₀‖ := by
        have hp2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
          simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
            (Nat.succ_le_succ (Nat.zero_le k))
        exact (mul_le_mul_of_nonneg_right hp2 hr.le).trans hx.1
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal ((hlip y y₀ x hge2).trans
        (div_le_div_of_nonneg_left (mul_nonneg hCK hr.le) (by positivity)
          (pow_le_pow_left₀ (by positivity) hx.1 (d + 1))))
    calc ∫⁻ x in A k, ‖K x y - K x y₀‖ₑ
        ≤ ∫⁻ _ in A k, ENNReal.ofReal (C_K * r / ((2 : ℝ) ^ (k + 1) * r) ^ (d + 1)) :=
          setLIntegral_mono' (hAm k) hpt
      _ = ENNReal.ofReal (C_K * r / ((2 : ℝ) ^ (k + 1) * r) ^ (d + 1)) * volume (A k) :=
          setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (C_K * r / ((2 : ℝ) ^ (k + 1) * r) ^ (d + 1)) *
            ENNReal.ofReal ((2 : ℝ) ^ ((k + 2) * d) * ((2 : ℝ) ^ d - 1) * r ^ d) :=
          mul_le_mul' le_rfl (hvol_A k)
      _ = ENNReal.ofReal (C_K * (2 : ℝ) ^ (d - 1) * ((2 : ℝ) ^ d - 1) * ((2 : ℝ)⁻¹) ^ k) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
          have hr_ne : r ≠ 0 := hr.ne'
          rw [mul_pow, show r ^ (d + 1) = r * r ^ d by rw [pow_succ']]
          have hpow2 : (2 : ℝ) ^ ((k + 2) * d) / ((2 : ℝ) ^ (k + 1)) ^ (d + 1) =
              (2 : ℝ) ^ (d - 1) * ((2 : ℝ)⁻¹) ^ k := by
            have hexp : d - 1 + (k + 1) * (d + 1) = (k + 2) * d + k := by
              zify [hd]; ring
            rw [← pow_mul, inv_pow, div_eq_iff (by positivity), mul_comm ((2 : ℝ) ^ (d - 1)),
              mul_assoc, ← pow_add, hexp, pow_add]
            field_simp
          calc C_K * r / (((2 : ℝ) ^ (k + 1)) ^ (d + 1) * (r * r ^ d)) *
                ((2 : ℝ) ^ ((k + 2) * d) * ((2 : ℝ) ^ d - 1) * r ^ d)
              = C_K * ((2 : ℝ) ^ ((k + 2) * d) / ((2 : ℝ) ^ (k + 1)) ^ (d + 1)) *
                  ((2 : ℝ) ^ d - 1) := by field_simp [hr_ne]
            _ = C_K * (2 : ℝ) ^ (d - 1) * ((2 : ℝ) ^ d - 1) * ((2 : ℝ)⁻¹) ^ k := by
                rw [hpow2]; ring
  have hgeom : ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ)⁻¹) ^ k) = 2 := by
    have h1 : ∀ k : ℕ, ENNReal.ofReal (((2 : ℝ)⁻¹) ^ k) = (2⁻¹ : ℝ≥0∞) ^ k := fun k ↦ by
      rw [ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2⁻¹), ENNReal.ofReal_inv_of_pos (by norm_num),
        ENNReal.ofReal_ofNat]
    simp_rw [h1, ENNReal.tsum_geometric]
    have hsub : (1 : ℝ≥0∞) - 2⁻¹ = 2⁻¹ := by
      have h : (1 : ℝ≥0∞) = 2⁻¹ + 2⁻¹ := by
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos (by norm_num),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
      nth_rw 1 [h]; exact ENNReal.add_sub_cancel_right (by simp)
    rw [hsub, inv_inv]
  calc ∫⁻ x in {x : Fin d → ℝ | 2 * r ≤ ‖x - y₀‖}, ‖K x y - K x y₀‖ₑ
      ≤ ∫⁻ x in ⋃ k : ℕ, A k, ‖K x y - K x y₀‖ₑ := lintegral_mono_set hcov
    _ ≤ ∑' k : ℕ, ∫⁻ x in A k, ‖K x y - K x y₀‖ₑ := lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (C_K * (2 : ℝ) ^ (d - 1) * ((2 : ℝ) ^ d - 1) * ((2 : ℝ)⁻¹) ^ k) :=
        ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (C_K * (2 : ℝ) ^ (d - 1) * ((2 : ℝ) ^ d - 1)) *
          ∑' k : ℕ, ENNReal.ofReal (((2 : ℝ)⁻¹) ^ k) := by
        have hc_nn : 0 ≤ C_K * (2 : ℝ) ^ (d - 1) * ((2 : ℝ) ^ d - 1) := by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
          exact mul_nonneg (mul_nonneg hCK (by positivity)) (by linarith)
        simp_rw [ENNReal.ofReal_mul hc_nn]
        exact ENNReal.tsum_mul_left
    _ = ENNReal.ofReal (C_K * (2 : ℝ) ^ d * ((2 : ℝ) ^ d - 1)) := by
        rw [hgeom, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_mul (by
            have : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
            exact mul_nonneg (mul_nonneg hCK (by positivity)) (by linarith))]
        congr 1
        have h2d : (2 : ℝ) ^ (d - 1) * 2 = (2 : ℝ) ^ d := by
          rw [← pow_succ, Nat.sub_add_cancel hd]
        calc C_K * (2 : ℝ) ^ (d - 1) * ((2 : ℝ) ^ d - 1) * 2
            = C_K * ((2 : ℝ) ^ (d - 1) * 2) * ((2 : ℝ) ^ d - 1) := by ring
          _ = C_K * (2 : ℝ) ^ d * ((2 : ℝ) ^ d - 1) := by rw [h2d]

end LipschitzKernelCriterion

end OptimizationDynamics.Foundations.MeasureTheory.Integral.CalderonZygmundOperator
