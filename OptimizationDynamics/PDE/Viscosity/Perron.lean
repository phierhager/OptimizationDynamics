/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Viscosity.Comparison
public import OptimizationDynamics.PDE.Viscosity.Stability
import OptimizationDynamics.Meta.Provenance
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
import Mathlib.Tactic.ReduceModChar

/-!
# Perron operations for first-order equations

Finite maxima of subsolutions and finite minima of supersolutions provide
the pointwise operations used in Perron's method.
-/

@[expose] public section

namespace OptimizationDynamics.PDE.Viscosity

open Set Filter Topology

/-- **The maximum of two viscosity subsolutions is a viscosity subsolution.**
At a touching point the maximum agrees with one of the two functions, and the test
function touches that one from above as well, so its inequality transfers. -/
theorem max_isViscositySubsolution (H : ℝ → ℝ → ℝ → ℝ) (Q : Set (ℝ × ℝ)) (J X : Set ℝ)
    (u v : ℝ → ℝ → ℝ)
    (hu : IsSubsolutionOn H Q J X u) (hv : IsSubsolutionOn H Q J X v) :
    IsSubsolutionOn H Q J X (fun t c ↦ max (u t c) (v t c)) := by
  intro φ φt φc t c ht hc hφt hφc hφtc hφcc hmax
  rcases max_cases (u t c) (v t c) with ⟨heq, hle⟩ | ⟨heq, hlt⟩
  · change φt t c + H c (max (u t c) (v t c)) (φc t c) ≤ 0
    rw [heq]
    refine hu φ φt φc t c ht hc hφt hφc hφtc hφcc ?_
    intro q hq
    have h1 : u q.1 q.2 ≤ max (u q.1 q.2) (v q.1 q.2) := le_max_left _ _
    have h2 : max (u q.1 q.2) (v q.1 q.2) - φ q.1 q.2
        ≤ max (u t c) (v t c) - φ t c := hmax hq
    change u q.1 q.2 - φ q.1 q.2 ≤ u t c - φ t c
    rw [← heq]
    linarith
  · change φt t c + H c (max (u t c) (v t c)) (φc t c) ≤ 0
    rw [heq]
    refine hv φ φt φc t c ht hc hφt hφc hφtc hφcc ?_
    intro q hq
    have h1 : v q.1 q.2 ≤ max (u q.1 q.2) (v q.1 q.2) := le_max_right _ _
    have h2 : max (u q.1 q.2) (v q.1 q.2) - φ q.1 q.2
        ≤ max (u t c) (v t c) - φ t c := hmax hq
    change v q.1 q.2 - φ q.1 q.2 ≤ v t c - φ t c
    rw [← heq]
    linarith

/-- **The minimum of two viscosity supersolutions is a viscosity supersolution** —
the mirror of `max_isViscositySubsolution`. -/
theorem min_isViscositySupersolution (H : ℝ → ℝ → ℝ → ℝ) (Q : Set (ℝ × ℝ)) (J X : Set ℝ)
    (u v : ℝ → ℝ → ℝ)
    (hu : IsSupersolutionOn H Q J X u) (hv : IsSupersolutionOn H Q J X v) :
    IsSupersolutionOn H Q J X (fun t c ↦ min (u t c) (v t c)) := by
  intro φ φt φc t c ht hc hφt hφc hφtc hφcc hmin
  rcases min_cases (u t c) (v t c) with ⟨heq, hle⟩ | ⟨heq, hlt⟩
  · change 0 ≤ φt t c + H c (min (u t c) (v t c)) (φc t c)
    rw [heq]
    refine hu φ φt φc t c ht hc hφt hφc hφtc hφcc ?_
    intro q hq
    have h1 : min (u q.1 q.2) (v q.1 q.2) ≤ u q.1 q.2 := min_le_left _ _
    have h2 : min (u t c) (v t c) - φ t c
        ≤ min (u q.1 q.2) (v q.1 q.2) - φ q.1 q.2 := hmin hq
    change u t c - φ t c ≤ u q.1 q.2 - φ q.1 q.2
    rw [← heq]
    linarith
  · change 0 ≤ φt t c + H c (min (u t c) (v t c)) (φc t c)
    rw [heq]
    refine hv φ φt φc t c ht hc hφt hφc hφtc hφcc ?_
    intro q hq
    have h1 : min (u q.1 q.2) (v q.1 q.2) ≤ v q.1 q.2 := min_le_right _ _
    have h2 : min (u t c) (v t c) - φ t c
        ≤ min (u q.1 q.2) (v q.1 q.2) - φ q.1 q.2 := hmin hq
    change v t c - φ t c ≤ v q.1 q.2 - φ q.1 q.2
    rw [← heq]
    linarith

/-- **The analytic core of Perron's method, for Hamiltonians continuous at tested spatial points.**
If `u` is upper semicontinuous on the contact set, dominates every member of a family `F` of upper
semicontinuous viscosity subsolutions, and is approximated from below by members of `F` at
nearby points, then `u` is a viscosity subsolution. The Hamiltonian is continuous
at tested points. -/
theorem isSubsolutionOn_of_recovery (H : ℝ → ℝ → ℝ → ℝ) (Q : Set (ℝ × ℝ)) (J X : Set ℝ)
    (hQc : IsCompact Q) (htest : J ×ˢ X ⊆ Q)
    (hopen : TestDomainIsRelativelyOpen Q J X)
    (hH : ∀ c ∈ X, ∀ z p : ℝ,
      ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ H q.1 q.2.1 q.2.2) (c, z, p))
    (F : Set (ℝ → ℝ → ℝ)) (u : ℝ → ℝ → ℝ)
    (hFsub : ∀ w ∈ F, IsSubsolutionOn H Q J X w)
    (hFusc : ∀ w ∈ F, UpperSemicontinuousOn (fun q : ℝ × ℝ ↦ w q.1 q.2) (Q))
    (hFle : ∀ w ∈ F, ∀ q ∈ Q, w q.1 q.2 ≤ u q.1 q.2)
    (hFsup : ∀ q ∈ Q, ∀ ε > 0, ∃ w ∈ F, ∃ q' ∈ Q,
      dist q' q < ε ∧ u q.1 q.2 - ε < w q'.1 q'.2)
    (huusc : UpperSemicontinuousOn (fun q : ℝ × ℝ ↦ u q.1 q.2) (Q)) :
    IsSubsolutionOn H Q J X u := by
  intro φ φt φc tb cb htb hcb hφt hφc hφtc hφcc hmax
  have hpbQ : ((tb, cb) : ℝ × ℝ) ∈ Q :=
    htest ⟨htb, hcb⟩
  -- the perturbed test function, with a strict maximum at the touching point
  set ψ : ℝ → ℝ → ℝ := fun t c ↦ φ t c + ((t - tb) ^ 2 + (c - cb) ^ 2) with hψdef
  set ψt : ℝ → ℝ → ℝ := fun t c ↦ φt t c + 2 * (t - tb) with hψtdef
  set ψc : ℝ → ℝ → ℝ := fun t c ↦ φc t c + 2 * (c - cb) with hψcdef
  have hψt : ∀ s x : ℝ, HasDerivAt (fun σ ↦ ψ σ x) (ψt s x) s := by
    intro s x
    have h0 : HasDerivAt (fun σ : ℝ ↦ σ - tb) 1 s := (hasDerivAt_id s).sub_const tb
    have h2 : HasDerivAt (fun σ : ℝ ↦ (σ - tb) * (σ - tb))
        (1 * (s - tb) + (s - tb) * 1) s := h0.fun_mul h0
    have hval : 1 * (s - tb) + (s - tb) * 1 = 2 * (s - tb) := by ring
    rw [hval] at h2
    have hfun : (fun σ : ℝ ↦ ψ σ x)
        = fun σ : ℝ ↦ φ σ x + ((σ - tb) * (σ - tb) + (x - cb) ^ 2) := by
      funext σ; simp only [hψdef]; ring
    rw [hfun]
    exact (hφt s x).add (h2.add_const _)
  have hψc : ∀ s x : ℝ, HasDerivAt (fun y ↦ ψ s y) (ψc s x) x := by
    intro s x
    have h0 : HasDerivAt (fun y : ℝ ↦ y - cb) 1 x := (hasDerivAt_id x).sub_const cb
    have h2 : HasDerivAt (fun y : ℝ ↦ (y - cb) * (y - cb))
        (1 * (x - cb) + (x - cb) * 1) x := h0.fun_mul h0
    have hval : 1 * (x - cb) + (x - cb) * 1 = 2 * (x - cb) := by ring
    rw [hval] at h2
    have hfun : (fun y : ℝ ↦ ψ s y)
        = fun y : ℝ ↦ φ s y + ((s - tb) ^ 2 + (y - cb) * (y - cb)) := by
      funext y; simp only [hψdef]; ring
    rw [hfun]
    exact (hφc s x).add (h2.const_add _)
  have hψtc : Continuous (fun q : ℝ × ℝ ↦ ψt q.1 q.2) := by
    simp only [hψtdef]; exact hφtc.add (by fun_prop)
  have hψcc : Continuous (fun q : ℝ × ℝ ↦ ψc q.1 q.2) := by
    simp only [hψcdef]; exact hφcc.add (by fun_prop)
  have hψcont : Continuous (fun q : ℝ × ℝ ↦ ψ q.1 q.2) :=
    testFun_continuous hψt hψc hψtc hψcc
  have hψt_at : ψt tb cb = φt tb cb := by simp [hψtdef]
  have hψc_at : ψc tb cb = φc tb cb := by simp [hψcdef]
  have hmaxψ : ∀ q ∈ Q, u q.1 q.2 - ψ q.1 q.2 ≤ u tb cb - ψ tb cb := by
    intro q hq
    have h : u q.1 q.2 - φ q.1 q.2 ≤ u tb cb - φ tb cb := hmax hq
    have hsq : 0 ≤ (q.1 - tb) ^ 2 + (q.2 - cb) ^ 2 := by positivity
    simp only [hψdef]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    linarith
  have hstrict : ∀ q ∈ Q, q ≠ ((tb, cb) : ℝ × ℝ) →
      u q.1 q.2 - ψ q.1 q.2 < u tb cb - ψ tb cb := by
    intro q hq hne
    have h : u q.1 q.2 - φ q.1 q.2 ≤ u tb cb - φ tb cb := hmax hq
    have hsq : 0 < (q.1 - tb) ^ 2 + (q.2 - cb) ^ 2 := by
      rcases eq_or_lt_of_le (sq_nonneg (q.1 - tb)) with h1 | h1
      · rcases eq_or_lt_of_le (sq_nonneg (q.2 - cb)) with h2 | h2
        · exact absurd (Prod.ext (by nlinarith [h1] : q.1 = tb)
            (by nlinarith [h2] : q.2 = cb)) hne
        · nlinarith
      · nlinarith [sq_nonneg (q.2 - cb)]
    simp only [hψdef]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    linarith
  -- an approximating sequence at the touching point
  have hchoice : ∀ n : ℕ, ∃ w ∈ F, ∃ q' ∈ Q,
      dist q' ((tb, cb) : ℝ × ℝ) < 1 / (n + 1 : ℝ) ∧
        u tb cb - 1 / (n + 1 : ℝ) < w q'.1 q'.2 := by
    intro n
    exact hFsup (tb, cb) hpbQ (1 / (n + 1 : ℝ)) (by positivity)
  choose w hwF q' hq'Q hq'dist hwgt using hchoice
  -- maximisers of `w n − ψ`
  have hexmax : ∀ n : ℕ, ∃ q ∈ Q,
      IsMaxOn (fun z : ℝ × ℝ ↦ w n z.1 z.2 - ψ z.1 z.2) (Q) q := by
    intro n
    have husc' : UpperSemicontinuousOn (fun z : ℝ × ℝ ↦ w n z.1 z.2 - ψ z.1 z.2)
        Q := by
      have hneg : UpperSemicontinuousOn (fun z : ℝ × ℝ ↦ -ψ z.1 z.2) (Q) :=
        (hψcont.neg).continuousOn.upperSemicontinuousOn
      have h := (hFusc (w n) (hwF n)).add hneg
      intro z hz y hy
      exact h z hz y (by linarith)
    exact husc'.exists_isMaxOn ⟨(tb, cb), hpbQ⟩ hQc
  choose p hpQ hpmax using hexmax
  have hεtend : Tendsto (fun n : ℕ ↦ 1 / (n + 1 : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hq'tend : Tendsto q' atTop (𝓝 ((tb, cb) : ℝ × ℝ)) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hεtend δ hδ
    refine ⟨N, fun n hn ↦ ?_⟩
    have h1 := hq'dist n
    have h2 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ))] at h2
    linarith
  have hψq'tend : Tendsto (fun n ↦ ψ (q' n).1 (q' n).2) atTop (𝓝 (ψ tb cb)) :=
    (hψcont.tendsto _).comp hq'tend
  -- the maximisers converge to the touching point
  have hconv : ∀ ρ > 0, ∀ᶠ n in atTop, dist (p n) ((tb, cb) : ℝ × ℝ) < ρ := by
    intro ρ hρ
    rcases (Q ∩ (Metric.ball ((tb, cb) : ℝ × ℝ) ρ)ᶜ).eq_empty_or_nonempty with
      hK | hK
    · filter_upwards with n
      by_contra hcon
      have hmem : p n ∈ Q ∩ (Metric.ball ((tb, cb) : ℝ × ℝ) ρ)ᶜ :=
        ⟨hpQ n, by simpa using not_lt.mp hcon⟩
      rw [hK] at hmem
      exact hmem
    · have hKc : IsCompact (Q ∩ (Metric.ball ((tb, cb) : ℝ × ℝ) ρ)ᶜ) :=
        hQc.inter_right Metric.isOpen_ball.isClosed_compl
      have huψ : UpperSemicontinuousOn (fun q : ℝ × ℝ ↦ u q.1 q.2 - ψ q.1 q.2)
          Q := by
        have hneg : UpperSemicontinuousOn (fun q : ℝ × ℝ ↦ -ψ q.1 q.2) (Q) :=
          (hψcont.neg).continuousOn.upperSemicontinuousOn
        have h := huusc.add hneg
        intro q hq y hy
        exact h q hq y (by linarith)
      obtain ⟨q₀, hq₀K, hq₀max⟩ :=
        (huψ.mono inter_subset_left).exists_isMaxOn hK hKc
      have hne : q₀ ≠ ((tb, cb) : ℝ × ℝ) := by
        intro h
        exact hq₀K.2 (by rw [h]; exact Metric.mem_ball_self hρ)
      have hgap := hstrict q₀ hq₀K.1 hne
      set η : ℝ := (u tb cb - ψ tb cb - (u q₀.1 q₀.2 - ψ q₀.1 q₀.2)) / 2 with hηdef
      have hη : 0 < η := by rw [hηdef]; linarith
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hεtend η hη
      obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp hψq'tend η hη
      filter_upwards [eventually_ge_atTop (max N N2)] with n hnN
      by_contra hcon
      have hmem : p n ∈ Q ∩ (Metric.ball ((tb, cb) : ℝ × ℝ) ρ)ᶜ :=
        ⟨hpQ n, by simpa using not_lt.mp hcon⟩
      have h1 : w n (q' n).1 (q' n).2 - ψ (q' n).1 (q' n).2
          ≤ w n (p n).1 (p n).2 - ψ (p n).1 (p n).2 := hpmax n (hq'Q n)
      have h2 : w n (p n).1 (p n).2 ≤ u (p n).1 (p n).2 := hFle (w n) (hwF n) (p n) (hpQ n)
      have h3 : u (p n).1 (p n).2 - ψ (p n).1 (p n).2 ≤ u q₀.1 q₀.2 - ψ q₀.1 q₀.2 :=
        hq₀max hmem
      have h4 : 1 / (n + 1 : ℝ) < η := by
        have h := hN n (le_trans (le_max_left _ _) hnN)
        rw [Real.dist_eq, sub_zero,
          abs_of_pos (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ))] at h
        exact h
      have h5 : |ψ (q' n).1 (q' n).2 - ψ tb cb| < η := by
        have h := hN2 n (le_trans (le_max_right _ _) hnN)
        rwa [Real.dist_eq] at h
      have h6 := hwgt n
      have h7 := abs_lt.mp h5
      rw [hηdef] at hη
      linarith
  have hptend : Tendsto p atTop (𝓝 ((tb, cb) : ℝ × ℝ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hconv ε hε)
    exact ⟨N, hN⟩
  have hpwithin : Tendsto p atTop (𝓝[Q] ((tb, cb) : ℝ × ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hptend
      (Filter.Eventually.of_forall hpQ)
  have hint : ∀ᶠ n in atTop, (p n).1 ∈ J ∧ (p n).2 ∈ X :=
    hpwithin.eventually (hopen (tb, cb) hpbQ ⟨htb, hcb⟩)
  have hineq : ∀ᶠ n in atTop,
      ψt (p n).1 (p n).2 + H (p n).2 (w n (p n).1 (p n).2) (ψc (p n).1 (p n).2) ≤ 0 := by
    filter_upwards [hint] with n hn
    have heta : ((p n).1, (p n).2) = p n := Prod.mk.eta
    exact hFsub (w n) (hwF n) ψ ψt ψc (p n).1 (p n).2 hn.1 hn.2 hψt hψc hψtc hψcc
      (by rw [heta]; exact hpmax n)
  -- the values converge as well
  have hψtend : Tendsto (fun n ↦ ψ (p n).1 (p n).2) atTop (𝓝 (ψ tb cb)) :=
    (hψcont.tendsto _).comp hptend
  have hwtend : Tendsto (fun n ↦ w n (p n).1 (p n).2) atTop (𝓝 (u tb cb)) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hψtend (δ / 3) (by linarith)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hεtend (δ / 3) (by linarith)
    obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp hψq'tend (δ / 3) (by linarith)
    refine ⟨max N₁ (max N₂ N₃), fun n hn ↦ ?_⟩
    have hn1 := hN₁ n (le_trans (le_max_left _ _) hn)
    have hn2 := hN₂ n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
    have hn3 := hN₃ n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn)
    have h1 : w n (q' n).1 (q' n).2 - ψ (q' n).1 (q' n).2
        ≤ w n (p n).1 (p n).2 - ψ (p n).1 (p n).2 := hpmax n (hq'Q n)
    have h2 : w n (p n).1 (p n).2 ≤ u (p n).1 (p n).2 := hFle (w n) (hwF n) (p n) (hpQ n)
    have h3 : u (p n).1 (p n).2 - ψ (p n).1 (p n).2 ≤ u tb cb - ψ tb cb :=
      hmaxψ (p n) (hpQ n)
    have h6 := hwgt n
    have h7 : 1 / (n + 1 : ℝ) < δ / 3 := by
      rw [Real.dist_eq, sub_zero,
        abs_of_pos (by positivity : (0 : ℝ) < 1 / (n + 1 : ℝ))] at hn2
      exact hn2
    rw [Real.dist_eq] at hn1 hn3 ⊢
    have h8 := abs_lt.mp hn1
    have h9 := abs_lt.mp hn3
    rw [abs_lt]
    constructor <;> linarith
  have hHtend : Tendsto (fun n ↦ ψt (p n).1 (p n).2
      + H (p n).2 (w n (p n).1 (p n).2) (ψc (p n).1 (p n).2)) atTop
      (𝓝 (ψt tb cb + H cb (u tb cb) (ψc tb cb))) := by
    have h1 : Tendsto (fun n ↦ ψt (p n).1 (p n).2) atTop (𝓝 (ψt tb cb)) :=
      (hψtc.tendsto _).comp hptend
    have h2 : Tendsto (fun n ↦ ψc (p n).1 (p n).2) atTop (𝓝 (ψc tb cb)) :=
      (hψcc.tendsto _).comp hptend
    have h3 : Tendsto (fun n ↦ (p n).2) atTop (𝓝 cb) :=
      (continuous_snd.tendsto _).comp hptend
    have h4 : Tendsto (fun n ↦ ((p n).2, w n (p n).1 (p n).2, ψc (p n).1 (p n).2)) atTop
        (𝓝 ((cb, u tb cb, ψc tb cb) : ℝ × ℝ × ℝ)) := by
      rw [nhds_prod_eq, nhds_prod_eq]
      exact h3.prodMk (hwtend.prodMk h2)
    have h5 : Tendsto (fun n ↦ H (p n).2 (w n (p n).1 (p n).2) (ψc (p n).1 (p n).2)) atTop
        (𝓝 (H cb (u tb cb) (ψc tb cb))) :=
      -- continuity of the Hamiltonian is used at the tested limit point
      (hH cb hcb (u tb cb) (ψc tb cb)).tendsto.comp h4
    exact h1.add h5
  have hle : ψt tb cb + H cb (u tb cb) (ψc tb cb) ≤ 0 := le_of_tendsto hHtend hineq
  rw [hψt_at, hψc_at] at hle
  exact hle

/-- **The usc envelope of a supremum of subsolutions is a subsolution**, for Hamiltonians
continuous at tested spatial points.
See [crandallishii1992] for the upper-envelope step in Perron’s method. -/
@[main_result, cite crandallishii1992 "Lemma 4.2, upper envelope of subsolutions"
  (relation := specializes)]
theorem uscEnvelope_sSup_isSubsolutionOn (H : ℝ → ℝ → ℝ → ℝ) (Q : Set (ℝ × ℝ)) (J X : Set ℝ)
    (hQc : IsCompact Q) (htest : J ×ˢ X ⊆ Q)
    (hopen : TestDomainIsRelativelyOpen Q J X)
    (hH : ∀ c ∈ X, ∀ z p : ℝ,
      ContinuousAt (fun q : ℝ × ℝ × ℝ ↦ H q.1 q.2.1 q.2.2) (c, z, p))
    (F : Set (ℝ → ℝ → ℝ)) (u ubar : ℝ → ℝ → ℝ)
    (hFsub : ∀ w ∈ F, IsSubsolutionOn H Q J X w)
    (hFusc : ∀ w ∈ F, UpperSemicontinuousOn (fun q : ℝ × ℝ ↦ w q.1 q.2) (Q))
    (hFle : ∀ w ∈ F, ∀ q ∈ Q, w q.1 q.2 ≤ u q.1 q.2)
    (hFsup : ∀ q ∈ Q, ∀ ε > 0, ∃ w ∈ F, u q.1 q.2 - ε < w q.1 q.2)
    (henv : IsUscEnvelope Q u ubar) :
    IsSubsolutionOn H Q J X ubar := by
  obtain ⟨husc, hle, happrox⟩ := henv
  refine isSubsolutionOn_of_recovery H Q J X hQc htest hopen hH F ubar hFsub hFusc
    (fun w hw q hq ↦ le_trans (hFle w hw q hq) (hle q hq)) ?_ husc
  intro q hq ε hε
  obtain ⟨q', hq'Q, hq'dist, hq'gt⟩ := happrox q hq (ε / 2) (by linarith)
  obtain ⟨w, hwF, hwgt⟩ := hFsup q' hq'Q (ε / 2) (by linarith)
  exact ⟨w, hwF, q', hq'Q, by linarith, by linarith⟩

end OptimizationDynamics.PDE.Viscosity
