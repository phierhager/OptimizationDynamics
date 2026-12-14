/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Viscosity.Basic
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

/-!
# Comparison for first-order Hamilton–Jacobi equations

The compact contact set and its relatively open test region are arguments.
The proof uses the first-order doubling of variables and the time tilt under
a local spatial modulus uniform in the slope.
-/

@[expose] public section

namespace OptimizationDynamics.PDE.Viscosity

open Set Filter Topology

/-- A **strict** subsolution: the viscosity inequality holds with a definite
defect `θ > 0`. -/
def IsStrictSubsolutionOn (H : ℝ → ℝ → ℝ → ℝ) (Q : Set (ℝ × ℝ)) (J X : Set ℝ)
    (θ : ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  ∀ φ φt φc : ℝ → ℝ → ℝ, ∀ t c : ℝ, t ∈ J → c ∈ X →
    (∀ s x : ℝ, HasDerivAt (fun σ ↦ φ σ x) (φt s x) s) →
    (∀ s x : ℝ, HasDerivAt (fun y ↦ φ s y) (φc s x) x) →
    Continuous (fun q : ℝ × ℝ ↦ φt q.1 q.2) →
    Continuous (fun q : ℝ × ℝ ↦ φc q.1 q.2) →
    IsMaxOn (fun q : ℝ × ℝ ↦ u q.1 q.2 - φ q.1 q.2) Q (t, c) →
    φt t c + H c (u t c) (φc t c) ≤ -θ

/-- **Tilting in time makes a subsolution strict.**  If the Hamiltonian is
nondecreasing in the value, `u − e·t` is an `e`-strict subsolution: the time
derivative of the test function picks up `+e`, and lowering the value can only
lower `H`. -/
theorem sub_time_isStrictSubsolutionOn {H : ℝ → ℝ → ℝ → ℝ} {Q : Set (ℝ × ℝ)} {J X : Set ℝ}
    (htime : ∀ t ∈ J, 0 ≤ t)
    (hmono : ∀ c ∈ X, ∀ z z' p : ℝ, z' ≤ z → H c z' p ≤ H c z p)
    {u : ℝ → ℝ → ℝ} (hsub : IsSubsolutionOn H Q J X u) {e : ℝ} (he : 0 < e) :
    IsStrictSubsolutionOn H Q J X e (fun t c ↦ u t c - e * t) := by
  intro φ φt φc t c ht hc hφt hφc hφtc hφcc hmax
  have hψt : ∀ s x : ℝ, HasDerivAt (fun σ ↦ φ σ x + e * σ) (φt s x + e) s := by
    intro s x
    have h : HasDerivAt (fun σ : ℝ ↦ e * σ) e s := by
      simpa using (hasDerivAt_id s).const_mul e
    exact (hφt s x).add h
  have hψc : ∀ s x : ℝ, HasDerivAt (fun y ↦ φ s y + e * s) (φc s x) x := fun s x ↦
    (hφc s x).add_const _
  have hmax' : IsMaxOn (fun q : ℝ × ℝ ↦ u q.1 q.2 - (φ q.1 q.2 + e * q.1))
      Q (t, c) := by
    intro q hq
    have h : u q.1 q.2 - e * q.1 - φ q.1 q.2 ≤ u t c - e * t - φ t c := hmax hq
    change u q.1 q.2 - (φ q.1 q.2 + e * q.1) ≤ u t c - (φ t c + e * t)
    linarith
  have h := hsub (fun s x ↦ φ s x + e * s) (fun s x ↦ φt s x + e) φc t c ht hc
    hψt hψc (by fun_prop) hφcc hmax'
  have hlow : H c (u t c - e * t) (φc t c) ≤ H c (u t c) (φc t c) := by
    refine hmono c hc (u t c) (u t c - e * t) (φc t c) ?_
    have : 0 ≤ e * t := mul_nonneg he.le (htime t ht)
    linarith
  change φt t c + H c (u t c - e * t) (φc t c) ≤ -e
  linarith

/-- Upper semicontinuity is inherited by the first component on a product. -/
theorem usc_comp_fst {f : ℝ × ℝ → ℝ} {Q : Set (ℝ × ℝ)}
    (hf : UpperSemicontinuousOn f Q) :
    UpperSemicontinuousOn (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦ f w.1) (Q ×ˢ Q) := by
  intro w hw y hy
  have h := hf w.1 hw.1 y hy
  have htend : Tendsto (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ z.1) (𝓝[Q ×ˢ Q] w) (𝓝[Q] w.1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      continuous_fst.continuousWithinAt ?_
    filter_upwards [self_mem_nhdsWithin] with z hz using hz.1
  exact htend.eventually h

/-- Upper semicontinuity is inherited by the second component on a product. -/
theorem usc_comp_snd {f : ℝ × ℝ → ℝ} {Q : Set (ℝ × ℝ)}
    (hf : UpperSemicontinuousOn f Q) :
    UpperSemicontinuousOn (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦ f w.2) (Q ×ˢ Q) := by
  intro w hw y hy
  have h := hf w.2 hw.2 y hy
  have htend : Tendsto (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ z.2) (𝓝[Q ×ˢ Q] w) (𝓝[Q] w.2) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      continuous_snd.continuousWithinAt ?_
    filter_upwards [self_mem_nhdsWithin] with z hz using hz.2
  exact htend.eventually h

/-- Along a sequence in `Q` converging to a point of `Q`, an upper semicontinuous
function is eventually below any value strictly above its limit value. -/
theorem usc_eventually_lt {f : ℝ × ℝ → ℝ} {Q : Set (ℝ × ℝ)}
    (hf : UpperSemicontinuousOn f Q) {A : ℝ × ℝ} (hA : A ∈ Q)
    {x : ℕ → ℝ × ℝ} (hx : ∀ n, x n ∈ Q) (hxt : Tendsto x atTop (𝓝 A))
    {y : ℝ} (hy : f A < y) : ∀ᶠ n in atTop, f (x n) < y := by
  have h := hf A hA y hy
  have htend : Tendsto x atTop (𝓝[Q] A) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxt
      (Filter.Eventually.of_forall hx)
  exact htend.eventually h

/-- Derivative of the squared displacement from a fixed point. -/
theorem hasDerivAt_sq_sub (a s : ℝ) :
    HasDerivAt (fun σ' : ℝ ↦ (σ' - a) ^ 2) (2 * (s - a)) s := by
  have h0 : HasDerivAt (fun σ' : ℝ ↦ σ' - a) 1 s := (hasDerivAt_id s).sub_const a
  have h1 : HasDerivAt (fun σ' : ℝ ↦ (σ' - a) * (σ' - a))
      (1 * (s - a) + (s - a) * 1) s := h0.fun_mul h0
  have hval : 1 * (s - a) + (s - a) * 1 = 2 * (s - a) := by ring
  rw [hval] at h1
  have hfun : (fun σ' : ℝ ↦ (σ' - a) ^ 2) = fun σ' : ℝ ↦ (σ' - a) * (σ' - a) := by
    funext σ'; ring
  rw [hfun]
  exact h1

private theorem hasDerivAt_sq_const_sub (a s : ℝ) :
    HasDerivAt (fun σ' : ℝ ↦ (a - σ') ^ 2) (-(2 * (a - s))) s := by
  have h0 : HasDerivAt (fun σ' : ℝ ↦ a - σ') (-1) s := by
    simpa using (hasDerivAt_id s).const_sub a
  have h1 : HasDerivAt (fun σ' : ℝ ↦ (a - σ') * (a - σ'))
      (-1 * (a - s) + (a - s) * -1) s := h0.fun_mul h0
  have hval : -1 * (a - s) + (a - s) * -1 = -(2 * (a - s)) := by ring
  rw [hval] at h1
  have hfun : (fun σ' : ℝ ↦ (a - σ') ^ 2) = fun σ' : ℝ ↦ (a - σ') * (a - σ') := by
    funext σ'; ring
  rw [hfun]
  exact h1

/-- Time derivative of the positive quadratic doubling penalty. -/
theorem hasDerivAt_quadPos (a b ε C : ℝ) (hε : ε ≠ 0) (s x : ℝ) :
    HasDerivAt (fun σ' : ℝ ↦ C + ((σ' - a) ^ 2 + (x - b) ^ 2) / (2 * ε))
      ((s - a) / ε) s := by
  have h3 := ((hasDerivAt_sq_sub a s).add_const ((x - b) ^ 2)).div_const (2 * ε)
  have hval : 2 * (s - a) / (2 * ε) = (s - a) / ε := by field_simp
  rw [hval] at h3
  exact h3.const_add C

/-- Spatial derivative of the positive quadratic doubling penalty. -/
theorem hasDerivAt_quadPos2 (a b ε C : ℝ) (hε : ε ≠ 0) (s x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ C + ((s - a) ^ 2 + (y - b) ^ 2) / (2 * ε))
      ((x - b) / ε) x := by
  have h3 := ((hasDerivAt_sq_sub b x).const_add ((s - a) ^ 2)).div_const (2 * ε)
  have hval : 2 * (x - b) / (2 * ε) = (x - b) / ε := by field_simp
  rw [hval] at h3
  exact h3.const_add C

/-- Time derivative of the negative quadratic doubling penalty. -/
theorem hasDerivAt_quadNeg (a b ε C : ℝ) (hε : ε ≠ 0) (s x : ℝ) :
    HasDerivAt (fun σ' : ℝ ↦ C - ((a - σ') ^ 2 + (b - x) ^ 2) / (2 * ε))
      ((a - s) / ε) s := by
  have h3 := ((hasDerivAt_sq_const_sub a s).add_const ((b - x) ^ 2)).div_const (2 * ε)
  have hval : -(2 * (a - s)) / (2 * ε) = -((a - s) / ε) := by field_simp
  rw [hval] at h3
  have h4 := h3.const_sub C
  have hval2 : -(-((a - s) / ε)) = (a - s) / ε := by ring
  rw [hval2] at h4
  exact h4

/-- Spatial derivative of the negative quadratic doubling penalty. -/
theorem hasDerivAt_quadNeg2 (a b ε C : ℝ) (hε : ε ≠ 0) (s x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ C - ((a - s) ^ 2 + (b - y) ^ 2) / (2 * ε))
      ((b - x) / ε) x := by
  have h3 := ((hasDerivAt_sq_const_sub b x).const_add ((a - s) ^ 2)).div_const (2 * ε)
  have hval : -(2 * (b - x)) / (2 * ε) = -((b - x) / ε) := by field_simp
  rw [hval] at h3
  have h4 := h3.const_sub C
  have hval2 : -(-((b - x) / ε)) = (b - x) / ε := by ring
  rw [hval2] at h4
  exact h4

variable {Q : Set (ℝ × ℝ)} {J X : Set ℝ}

/-- Spatial equicontinuity near every point of `X`, uniformly over slopes and
over the values permitted by `P`. -/
def HasLocalSpatialModulus (H : ℝ → ℝ → ℝ → ℝ) (X : Set ℝ) (P : ℝ → Prop) : Prop :=
  ∀ x ∈ X, ∀ η > 0, ∃ r > 0, ∀ c y, c ∈ X → y ∈ X → |c - x| < r → |y - x| < r →
    ∀ z p, P z → H c z p - H y z p ≤ η

/-- Admissible contact points are relatively open in the contact set. -/
def TestDomainIsRelativelyOpen (Q : Set (ℝ × ℝ)) (J X : Set ℝ) : Prop :=
  ∀ q ∈ Q, q ∈ J ×ˢ X → J ×ˢ X ∈ 𝓝[Q] q

/-- First-order comparison by doubling both time and space variables.
The subsolution is bounded and strictly satisfies its viscosity inequality.
The Hamiltonian is monotone in the value and locally equicontinuous in space.
On the part of the compact contact set where the equation is not imposed,
the subsolution is ordered below the supersolution.
The first-order compact-set argument specializes the doubling method in [crandallishii1992]. -/
@[main_result, cite crandallishii1992 "Section 3, comparison via doubling of variables"
  (relation := specializes)]
theorem comparison_of_strict_subsolution (H : ℝ → ℝ → ℝ → ℝ) (θ C : ℝ)
    (hQc : IsCompact Q) (hopen : TestDomainIsRelativelyOpen Q J X)
    (hθ : 0 < θ)
    (hmono : ∀ c ∈ X, ∀ z z' p : ℝ, z' ≤ z → H c z' p ≤ H c z p)
    (hmod : HasLocalSpatialModulus H X (fun _ ↦ True))
    (u v : ℝ → ℝ → ℝ)
    (hu : UpperSemicontinuousOn (fun q : ℝ × ℝ ↦ u q.1 q.2) Q)
    (hv : LowerSemicontinuousOn (fun q : ℝ × ℝ ↦ v q.1 q.2) Q)
    (hubdd : ∀ q ∈ Q, |u q.1 q.2| ≤ C)
    (hsub : IsStrictSubsolutionOn H Q J X θ u) (hsuper : IsSupersolutionOn H Q J X v)
    (hboundary : ∀ q ∈ Q, q ∉ J ×ˢ X → u q.1 q.2 ≤ v q.1 q.2) :
    ∀ q ∈ Q, u q.1 q.2 ≤ v q.1 q.2 := by
  by_contra hcon
  simp only [not_forall, not_le] at hcon
  obtain ⟨q₀, hq₀, hlt⟩ := hcon
  -- the maximum of `u − v`, attained by upper semicontinuity
  have hvneg : UpperSemicontinuousOn (fun q : ℝ × ℝ ↦ -v q.1 q.2) (Q) :=
    hv.neg
  have huv : UpperSemicontinuousOn (fun q : ℝ × ℝ ↦ u q.1 q.2 - v q.1 q.2)
      (Q) := by
    have h := hu.add hvneg
    intro q hq y hy
    exact h q hq y (by linarith)
  obtain ⟨P, hPQ, hPmax⟩ := huv.exists_isMaxOn ⟨q₀, hq₀⟩ hQc
  set σ : ℝ := u P.1 P.2 - v P.1 P.2 with hσdef
  have hσ : 0 < σ := lt_of_lt_of_le (by linarith) (hPmax hq₀)
  -- the doubled functionals and their maximisers
  set ε : ℕ → ℝ := fun n ↦ 1 / (n + 1 : ℝ) with hεdef
  have hεpos : ∀ n, 0 < ε n := fun n ↦ by rw [hεdef]; positivity
  have hεtend : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set Φ : ℕ → (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun n w ↦
    u w.1.1 w.1.2 - v w.2.1 w.2.2
      - ((w.1.1 - w.2.1) ^ 2 + (w.1.2 - w.2.2) ^ 2) / (2 * ε n) with hΦdef
  have hΦusc : ∀ n, UpperSemicontinuousOn (Φ n) ((Q ×ˢ Q)) := by
    intro n
    have h1 : UpperSemicontinuousOn
        (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦ u w.1.1 w.1.2) ((Q ×ˢ Q)) :=
      usc_comp_fst hu
    have h2 : UpperSemicontinuousOn
        (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦ -v w.2.1 w.2.2) ((Q ×ˢ Q)) :=
      usc_comp_snd (f := fun q : ℝ × ℝ ↦ -v q.1 q.2) (Q := Q) hvneg
    have h3 : ContinuousOn (fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦
        -(((w.1.1 - w.2.1) ^ 2 + (w.1.2 - w.2.2) ^ 2) / (2 * ε n)))
        ((Q ×ˢ Q)) := by fun_prop
    have h4 := (h1.add h2).add h3.upperSemicontinuousOn
    have hfun : Φ n = fun w : (ℝ × ℝ) × (ℝ × ℝ) ↦
        (u w.1.1 w.1.2 + -v w.2.1 w.2.2)
          + -(((w.1.1 - w.2.1) ^ 2 + (w.1.2 - w.2.2) ^ 2) / (2 * ε n)) := by
      funext w; simp only [hΦdef]; ring
    rw [hfun]
    exact h4
  have hprodc : IsCompact ((Q ×ˢ Q)) := hQc.prod hQc
  have hprodne : ((Q ×ˢ Q)).Nonempty := ⟨(q₀, q₀), ⟨hq₀, hq₀⟩⟩
  have hmaxex : ∀ n : ℕ, ∃ w ∈ (Q ×ˢ Q),
      IsMaxOn (Φ n) ((Q ×ˢ Q)) w :=
    fun n ↦ (hΦusc n).exists_isMaxOn hprodne hprodc
  choose W hWQ hWmax using hmaxex
  have hWmax' : ∀ n, ∀ z ∈ (Q ×ˢ Q), Φ n z ≤ Φ n (W n) :=
    fun n z hz ↦ hWmax n hz
  -- the penalisation is bounded, so the two points collapse
  have hpen : ∀ n, ((W n).1.1 - (W n).2.1) ^ 2 + ((W n).1.2 - (W n).2.2) ^ 2
      ≤ 4 * C * ε n := by
    intro n
    have h := hWmax' n ((W n).2, (W n).2) ⟨(hWQ n).2, (hWQ n).2⟩
    simp only [hΦdef] at h
    have hz : (((W n).2.1 - (W n).2.1) ^ 2 + ((W n).2.2 - (W n).2.2) ^ 2) / (2 * ε n) = 0 := by
      simp
    rw [hz] at h
    have h1 := abs_le.mp (hubdd (W n).1 (hWQ n).1)
    have h2 := abs_le.mp (hubdd (W n).2 (hWQ n).2)
    have hεn : 0 < 2 * ε n := by linarith [hεpos n]
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add'] at h
    have hle : (((W n).1.1 - (W n).2.1) ^ 2 + ((W n).1.2 - (W n).2.2) ^ 2) / (2 * ε n)
        ≤ 2 * C := by linarith
    rw [div_le_iff₀ hεn] at hle
    linarith
  have hdtend : Tendsto
      (fun n ↦ ((W n).1.1 - (W n).2.1) ^ 2 + ((W n).1.2 - (W n).2.2) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ by positivity) hpen ?_
    have := hεtend.const_mul (4 * C)
    simpa using this
  -- a convergent subsequence of maximisers
  obtain ⟨A, hAQ, ρ, hρmono, hρtend⟩ := hprodc.tendsto_subseq hWQ
  have hA1 : Tendsto (fun n ↦ (W (ρ n)).1) atTop (𝓝 A.1) :=
    (continuous_fst.tendsto _).comp hρtend
  have hA2 : Tendsto (fun n ↦ (W (ρ n)).2) atTop (𝓝 A.2) :=
    (continuous_snd.tendsto _).comp hρtend
  -- the two limit points coincide
  have hd0 : Tendsto (fun n ↦ ((W (ρ n)).1.1 - (W (ρ n)).2.1) ^ 2
      + ((W (ρ n)).1.2 - (W (ρ n)).2.2) ^ 2) atTop (𝓝 0) :=
    hdtend.comp hρmono.tendsto_atTop
  have hcomp : ∀ (g : ℝ × ℝ → ℝ), Continuous g →
      Tendsto (fun n ↦ (g (W (ρ n)).1 - g (W (ρ n)).2) ^ 2) atTop (𝓝 0) →
      g A.1 = g A.2 := by
    intro g hg hsq
    have habs : Tendsto (fun n ↦ |g (W (ρ n)).1 - g (W (ρ n)).2|) atTop (𝓝 0) := by
      have h := hsq.sqrt
      simpa [Real.sqrt_sq_eq_abs] using h
    have hzero : Tendsto (fun n ↦ g (W (ρ n)).1 - g (W (ρ n)).2) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa using habs
    have hlim : Tendsto (fun n ↦ g (W (ρ n)).1 - g (W (ρ n)).2) atTop
        (𝓝 (g A.1 - g A.2)) := ((hg.tendsto _).comp hA1).sub ((hg.tendsto _).comp hA2)
    have := tendsto_nhds_unique hlim hzero
    linarith [sub_eq_zero.mp this]
  have hAeq : A.1 = A.2 := by
    have h1 : (A.1).1 = (A.2).1 := by
      refine hcomp (fun q ↦ q.1) continuous_fst ?_
      refine squeeze_zero (fun n ↦ sq_nonneg _) (fun n ↦ ?_) hd0
      nlinarith [sq_nonneg ((W (ρ n)).1.2 - (W (ρ n)).2.2)]
    have h2 : (A.1).2 = (A.2).2 := by
      refine hcomp (fun q ↦ q.2) continuous_snd ?_
      refine squeeze_zero (fun n ↦ sq_nonneg _) (fun n ↦ ?_) hd0
      nlinarith [sq_nonneg ((W (ρ n)).1.1 - (W (ρ n)).2.1)]
    exact Prod.ext h1 h2
  -- the limit realises the maximum gap
  have hgap : σ ≤ u A.1.1 A.1.2 - v A.1.1 A.1.2 := by
    by_contra hcon2
    push Not at hcon2
    set δ : ℝ := (σ - (u A.1.1 A.1.2 - v A.1.1 A.1.2)) / 2 with hδdef
    have hδ : 0 < δ := by rw [hδdef]; linarith
    have hev1 : ∀ᶠ n in atTop, u (W (ρ n)).1.1 (W (ρ n)).1.2 < u A.1.1 A.1.2 + δ := by
      have := usc_eventually_lt hu hAQ.1 (fun n ↦ (hWQ (ρ n)).1) hA1
        (y := u A.1.1 A.1.2 + δ) (by linarith)
      exact this
    have hev2 : ∀ᶠ n in atTop, v A.1.1 A.1.2 - δ < v (W (ρ n)).2.1 (W (ρ n)).2.2 := by
      have hAeq2 : A.2 = A.1 := hAeq.symm
      have h := usc_eventually_lt hvneg hAQ.1 (fun n ↦ (hWQ (ρ n)).2)
        (hAeq2 ▸ hA2) (y := -v A.1.1 A.1.2 + δ) (by linarith)
      filter_upwards [h] with n hn
      linarith
    obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
    have hM : σ ≤ Φ (ρ n) (W (ρ n)) := by
      have h := hWmax' (ρ n) (P, P) ⟨hPQ, hPQ⟩
      simp only [hΦdef] at h
      have hz : ((P.1 - P.1) ^ 2 + (P.2 - P.2) ^ 2) / (2 * ε (ρ n)) = 0 := by simp
      rw [hz] at h
      simp only [hσdef]
      linarith
    have hpn : 0 ≤ (((W (ρ n)).1.1 - (W (ρ n)).2.1) ^ 2
        + ((W (ρ n)).1.2 - (W (ρ n)).2.2) ^ 2) / (2 * ε (ρ n)) := by
      have := hεpos (ρ n); positivity
    simp only [hΦdef] at hM
    linarith
  have hAint : A.1 ∈ J ×ˢ X := by
    by_contra h
    linarith [hboundary A.1 hAQ.1 h]
  obtain ⟨r, hr, hmodr⟩ := hmod A.1.2 hAint.2 (θ / 2) (by linarith)
  have hA2' : Tendsto (fun n ↦ (W (ρ n)).2) atTop (𝓝 A.1) :=
    hAeq.symm ▸ hA2
  have hwithin₁ : Tendsto (fun n ↦ (W (ρ n)).1) atTop (𝓝[Q] A.1) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hA1
      (Filter.Eventually.of_forall fun n ↦ (hWQ (ρ n)).1)
  have hwithin₂ : Tendsto (fun n ↦ (W (ρ n)).2) atTop (𝓝[Q] A.1) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hA2'
      (Filter.Eventually.of_forall fun n ↦ (hWQ (ρ n)).2)
  have hclose₁ : ∀ᶠ n in atTop, |(W (ρ n)).1.2 - A.1.2| < r :=
    by
    have h := (((continuous_snd.tendsto _).comp hA1).sub_const A.1.2).abs
    rw [sub_self, abs_zero] at h
    exact h.eventually_lt_const hr
  have hclose₂ : ∀ᶠ n in atTop, |(W (ρ n)).2.2 - A.1.2| < r :=
    by
    have h := (((continuous_snd.tendsto _).comp hA2').sub_const A.1.2).abs
    rw [sub_self, abs_zero] at h
    exact h.eventually_lt_const hr
  obtain ⟨n, hn₁, hn₂, hclose₁n, hclose₂n⟩ :=
    ((hwithin₁.eventually (hopen A.1 hAQ.1 hAint)).and
      ((hwithin₂.eventually (hopen A.1 hAQ.1 hAint)).and
        (hclose₁.and hclose₂))).exists
  obtain ⟨htbmem, hcbmem⟩ := hn₁
  obtain ⟨hsbmem, hxbmem⟩ := hn₂
  -- the two viscosity inequalities at the maximiser
  set m : ℕ := ρ n with hmdef
  set tb : ℝ := (W m).1.1
  set cb : ℝ := (W m).1.2
  set sb : ℝ := (W m).2.1
  set xb : ℝ := (W m).2.2
  have hεm : ε m ≠ 0 := ne_of_gt (hεpos m)
  have hmaxpair : ∀ a b s x : ℝ, ((a, b) : ℝ × ℝ) ∈ Q →
      ((s, x) : ℝ × ℝ) ∈ Q →
      u a b - v s x - ((a - s) ^ 2 + (b - x) ^ 2) / (2 * ε m)
        ≤ u tb cb - v sb xb - ((tb - sb) ^ 2 + (cb - xb) ^ 2) / (2 * ε m) := by
    intro a b s x h1 h2
    exact hWmax' m ((a, b), (s, x)) (Set.mk_mem_prod h1 h2)
  have hsubineq : (tb - sb) / ε m + H cb (u tb cb) ((cb - xb) / ε m) ≤ -θ := by
    refine hsub (fun t c ↦ v sb xb + ((t - sb) ^ 2 + (c - xb) ^ 2) / (2 * ε m))
      (fun s _ ↦ (s - sb) / ε m) (fun _ x ↦ (x - xb) / ε m) tb cb htbmem hcbmem
      (fun s x ↦ hasDerivAt_quadPos sb xb (ε m) (v sb xb) hεm s x)
      (fun s x ↦ hasDerivAt_quadPos2 sb xb (ε m) (v sb xb) hεm s x)
      (by fun_prop) (by fun_prop) ?_
    intro q hq
    have h := hmaxpair q.1 q.2 sb xb hq (hWQ m).2
    change u q.1 q.2 - (v sb xb + ((q.1 - sb) ^ 2 + (q.2 - xb) ^ 2) / (2 * ε m))
      ≤ u tb cb - (v sb xb + ((tb - sb) ^ 2 + (cb - xb) ^ 2) / (2 * ε m))
    linarith
  have hsuperineq : 0 ≤ (tb - sb) / ε m + H xb (v sb xb) ((cb - xb) / ε m) := by
    refine hsuper (fun s x ↦ u tb cb - ((tb - s) ^ 2 + (cb - x) ^ 2) / (2 * ε m))
      (fun s _ ↦ (tb - s) / ε m) (fun _ x ↦ (cb - x) / ε m) sb xb hsbmem hxbmem
      (fun s x ↦ hasDerivAt_quadNeg tb cb (ε m) (u tb cb) hεm s x)
      (fun s x ↦ hasDerivAt_quadNeg2 tb cb (ε m) (u tb cb) hεm s x)
      (by fun_prop) (by fun_prop) ?_
    intro q hq
    have h := hmaxpair tb cb q.1 q.2 (hWQ m).1 hq
    change v sb xb - (u tb cb - ((tb - sb) ^ 2 + (cb - xb) ^ 2) / (2 * ε m))
      ≤ v q.1 q.2 - (u tb cb - ((tb - q.1) ^ 2 + (cb - q.2) ^ 2) / (2 * ε m))
    linarith
  -- the structural contradiction
  have hMσ : σ ≤ u tb cb - v sb xb - ((tb - sb) ^ 2 + (cb - xb) ^ 2) / (2 * ε m) := by
    have h := hmaxpair P.1 P.2 P.1 P.2 hPQ hPQ
    have hz : ((P.1 - P.1) ^ 2 + (P.2 - P.2) ^ 2) / (2 * ε m) = 0 := by simp
    rw [hz] at h
    simp only [hσdef]
    linarith
  have hpenpos : 0 ≤ ((tb - sb) ^ 2 + (cb - xb) ^ 2) / (2 * ε m) := by
    have := hεpos m; positivity
  have hvalgap : σ ≤ u tb cb - v sb xb := by linarith
  have hHle : H cb (u tb cb) ((cb - xb) / ε m) - H xb (v sb xb) ((cb - xb) / ε m) ≤ -θ := by
    linarith
  have hmono' : H cb (v sb xb) ((cb - xb) / ε m)
      ≤ H cb (u tb cb) ((cb - xb) / ε m) :=
    hmono cb hcbmem (u tb cb) (v sb xb) ((cb - xb) / ε m) (by linarith)
  have hmod' : H xb (v sb xb) ((cb - xb) / ε m) - H cb (v sb xb) ((cb - xb) / ε m)
      ≤ θ / 2 :=
    hmodr xb cb hxbmem hcbmem hclose₂n hclose₁n (v sb xb) ((cb - xb) / ε m) trivial
  linarith

/-- Truncation of the *value* to `[−R, R]`. -/
private noncomputable def valClamp (R z : ℝ) : ℝ := max (-R) (min R z)

private theorem valClamp_mem {R z : ℝ} (hR : 0 ≤ R) : |valClamp R z| ≤ R := by
  rw [abs_le, valClamp]
  constructor
  · exact le_max_left _ _
  · exact max_le (by linarith) (min_le_left _ _)

private theorem valClamp_mono {R : ℝ} {z z' : ℝ} (h : z' ≤ z) : valClamp R z' ≤ valClamp R z := by
  unfold valClamp
  exact max_le_max le_rfl (min_le_min le_rfl h)

private theorem valClamp_eq_self {R z : ℝ} (hz : |z| ≤ R) : valClamp R z = z := by
  rw [abs_le] at hz
  unfold valClamp
  rw [min_eq_right hz.2, max_eq_right hz.1]

/-- Comparison on a compact contact set for a proper first-order Hamiltonian.
Value monotonicity and the spatial modulus only need to hold on the bounded range
of the sub- and supersolution. The time tilt passes to the limit at zero. -/
theorem comparison_of_bounded_range (H : ℝ → ℝ → ℝ → ℝ) (T R : ℝ)
    (hQc : IsCompact Q) (hopen : TestDomainIsRelativelyOpen Q J X)
    (hQtime : ∀ q ∈ Q, q.1 ∈ Icc 0 T) (hJtime : ∀ t ∈ J, 0 ≤ t)
    (htest : J ×ˢ X ⊆ Q) (hR : 0 ≤ R)
    (hmono : ∀ c ∈ X, ∀ z z' p : ℝ, |z| ≤ R → |z'| ≤ R → z' ≤ z → H c z' p ≤ H c z p)
    (hmod : HasLocalSpatialModulus H X (fun z ↦ |z| ≤ R))
    (u v : ℝ → ℝ → ℝ)
    (hu : UpperSemicontinuousOn (fun q : ℝ × ℝ ↦ u q.1 q.2) Q)
    (hv : LowerSemicontinuousOn (fun q : ℝ × ℝ ↦ v q.1 q.2) Q)
    (hub : ∀ q ∈ Q, |u q.1 q.2| ≤ R) (hvb : ∀ q ∈ Q, |v q.1 q.2| ≤ R)
    (hsub : IsSubsolutionOn H Q J X u) (hsuper : IsSupersolutionOn H Q J X v)
    (hboundary : ∀ q ∈ Q, q ∉ J ×ˢ X → u q.1 q.2 ≤ v q.1 q.2) :
    ∀ q ∈ Q, u q.1 q.2 ≤ v q.1 q.2 := by
  -- the value-clamped Hamiltonian, globally monotone, with an all-values cost modulus
  set Ht : ℝ → ℝ → ℝ → ℝ := fun c z p ↦ H c (valClamp R z) p with hHtdef
  have hagree : ∀ c z p : ℝ, |z| ≤ R → Ht c z p = H c z p := by
    intro c z p hz
    simp only [hHtdef, valClamp_eq_self hz]
  have hmono' : ∀ c ∈ X, ∀ z z' p : ℝ, z' ≤ z → Ht c z' p ≤ Ht c z p := by
    intro c hc z z' p hzz
    simp only [hHtdef]
    exact hmono c hc (valClamp R z) (valClamp R z') p
      (valClamp_mem hR) (valClamp_mem hR) (valClamp_mono hzz)
  have hmod' : HasLocalSpatialModulus Ht X (fun _ ↦ True) := by
    intro x hx η hη
    obtain ⟨r, hr, h⟩ := hmod x hx η hη
    exact ⟨r, hr, fun c y hc hy hcx hyx z p _ ↦ h c y hc hy hcx hyx _ p (valClamp_mem hR)⟩
  -- the solutions transfer to `Ht`
  have hsub' : IsSubsolutionOn Ht Q J X u := by
    intro φ φt φc t c ht hc hφt hφc hφtc hφcc hmax
    have hq : ((t, c) : ℝ × ℝ) ∈ Q := htest ⟨ht, hc⟩
    rw [hagree c (u t c) (φc t c) (hub _ hq)]
    exact hsub φ φt φc t c ht hc hφt hφc hφtc hφcc hmax
  have hsuper' : IsSupersolutionOn Ht Q J X v := by
    intro φ φt φc t c ht hc hφt hφc hφtc hφcc hmin
    have hq : ((t, c) : ℝ × ℝ) ∈ Q := htest ⟨ht, hc⟩
    rw [hagree c (v t c) (φc t c) (hvb _ hq)]
    exact hsuper φ φt φc t c ht hc hφt hφc hφtc hφcc hmin
  -- for every tilt the comparison holds
  rintro ⟨t, c⟩ hq
  have ht := hQtime (t, c) hq
  have key : ∀ e : ℝ, 0 < e → u t c - e * t ≤ v t c := by
    intro e he
    have hutilt : UpperSemicontinuousOn
        (fun q : ℝ × ℝ ↦ u q.1 q.2 - e * q.1) (Q) := by
      have hcont : LowerSemicontinuousOn (fun q : ℝ × ℝ ↦ e * q.1) (Q) :=
        (Continuous.continuousOn (by fun_prop)).lowerSemicontinuousOn
      have h := hu.add hcont.neg
      intro q hq y hy
      have hy' : u q.1 q.2 + -(e * q.1) < y := by
        have : u q.1 q.2 - e * q.1 < y := hy
        linarith
      have hev := h q hq y hy'
      filter_upwards [hev] with z hz
      have hz' : u z.1 z.2 + -(e * z.1) < y := hz
      change u z.1 z.2 - e * z.1 < y
      linarith
    have hbtilt : ∀ q ∈ Q, |u q.1 q.2 - e * q.1| ≤ R + e * T := by
      intro q hq
      have h1 := hub q hq
      have h2 : 0 ≤ e * q.1 := mul_nonneg he.le (hQtime q hq).1
      have h3 : e * q.1 ≤ e * T := mul_le_mul_of_nonneg_left (hQtime q hq).2 he.le
      rw [abs_le] at h1 ⊢
      constructor <;> [linarith [h1.1]; linarith [h1.2]]
    have hstrict := sub_time_isStrictSubsolutionOn hJtime hmono' hsub' he
    exact comparison_of_strict_subsolution Ht e (R + e * T) hQc hopen he
      hmono' hmod' (fun s x ↦ u s x - e * s) v hutilt hv hbtilt hstrict hsuper'
      (fun z hz hzb ↦ sub_le_self _ (mul_nonneg he.le (hQtime z hz).1) |>.trans
        (hboundary z hz hzb)) (t, c) hq
  -- and the tilt can be sent to zero
  by_contra hcon
  push Not at hcon
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · have h := key 1 one_pos
    have ht0 : t = 0 := h0.symm
    rw [ht0] at h hcon
    simp at h
    linarith
  · have hpos : 0 < u t c - v t c := by linarith
    have h := key ((u t c - v t c) / (2 * t)) (by positivity)
    rw [div_mul_eq_mul_div, mul_comm] at h
    have hrw : t * (u t c - v t c) / (2 * t) = (u t c - v t c) / 2 := by
      field_simp
    rw [hrw] at h
    linarith

end OptimizationDynamics.PDE.Viscosity
