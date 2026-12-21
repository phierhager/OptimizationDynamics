/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.GeneralIrreducibility
import OptimizationDynamics.Probability.FiniteKernelMatrix
import OptimizationDynamics.Meta.Provenance
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import OptimizationDynamics.Probability.FiniteKernel

/-!
# Exact period, `d`-cycles, and aperiodicity for finite Markov chains

For any finite stochastic matrix `K : Matrix S S ℝ`, this module connects classical
return-time `gcd` periods to the general-state small-set period and `d`-cycle calculus of
`OptimizationDynamics.Probability.GeneralIrreducibility`:

* `stateReturnSet K s`: positive return times `{n | 0 < n ∧ 0 < (K ^ n) s s}`, proved
  identically equal to `Kernel.returnTimeSet (toKernel hK) {s} (Measure.dirac s)`.
* `statePeriod K s`: `Kernel.setGcd (stateReturnSet K s)`, agreeing identically with
  `Kernel.smallSetPeriod (toKernel hK) {s} (Measure.dirac s)`.
* **Class property**: for an irreducible chain, every state has positive period and all states
  share the same period.
* **Exact `d`-cycle partition**: for an irreducible chain with period `d = statePeriod K s₀`,
  the residue classes `D i = {t | ∃ n, n % d = i.val ∧ 0 < (K ^ n) s₀ t}` form a strict
  `d`-cycle partitioning `S` into `d` nonempty pairwise disjoint classes.
* **Full aperiodicity equivalence**: for an irreducible finite chain, `statePeriod K s₀ = 1`,
  `Matrix.IsPrimitive K`, eventual strict positivity of all entries, consecutive return times
  at every state, and absence of any nontrivial strict `d`-cycle partitioning `S` are all
  equivalent.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Function Set
open scoped ENNReal NNReal

namespace OptimizationDynamics.FiniteProbability

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The positive return-time set of a state `s` in a finite stochastic matrix `K`. -/
def stateReturnSet (K : Matrix S S ℝ) (s : S) : Set ℕ :=
  {n : ℕ | 0 < n ∧ 0 < (K ^ n) s s}

/-- The period of a state `s`: the greatest common divisor of its positive return times. -/
noncomputable def statePeriod (K : Matrix S S ℝ) (s : S) : ℕ :=
  Kernel.setGcd (stateReturnSet K s)

/-- Positive return times are closed under addition for any nonnegative matrix. -/
theorem stateReturnSet_add_mem {K : Matrix S S ℝ} (hK : ∀ s t, 0 ≤ K s t) (s : S)
    {m n : ℕ} (hm : m ∈ stateReturnSet K s) (hn : n ∈ stateReturnSet K s) :
    m + n ∈ stateReturnSet K s := by
  refine ⟨Nat.add_pos_left hm.1 n, ?_⟩
  rw [pow_add, Matrix.mul_apply]
  exact (mul_pos hm.2 hn.2).trans_le (single_le_sum
    (fun v _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hK m s v) (Matrix.pow_apply_nonneg hK n v s))
    (mem_univ s))

/-- Every state of an irreducible stochastic matrix has a positive return time. -/
theorem stateReturnSet_nonempty_of_irreducible {K : Matrix S S ℝ}
    (hI : Matrix.IsIrreducible K) (s : S) :
    (stateReturnSet K s).Nonempty := by
  obtain ⟨n, hn, hpos⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hI.nonneg).mp hI s s
  exact ⟨n, hn, hpos⟩

/-- **Period is a class property**: under irreducibility, every state has the same period. -/
theorem statePeriod_eq_of_irreducible {K : Matrix S S ℝ}
    (hI : Matrix.IsIrreducible K) (s t : S) :
    statePeriod K s = statePeriod K t := by
  have hdvd (a b : S) : statePeriod K a ∣ statePeriod K b := by
    obtain ⟨p, hp, hpa⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hI.nonneg).mp hI a b
    obtain ⟨q, hq, hqb⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hI.nonneg).mp hI b a
    have hmul_pos (u v : S) {m n : ℕ} (hm : 0 < (K ^ m) u v) (hn : 0 < (K ^ n) v u) :
        0 < (K ^ (m + n)) u u := by
      rw [pow_add, Matrix.mul_apply]
      exact (mul_pos hm hn).trans_le (single_le_sum
        (fun w _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hI.nonneg m u w)
          (Matrix.pow_apply_nonneg hI.nonneg n w u)) (mem_univ v))
    have hpq : p + q ∈ stateReturnSet K a := ⟨Nat.add_pos_left hp q, hmul_pos a b hpa hqb⟩
    have hd_pq : statePeriod K a ∣ p + q := Kernel.setGcd_dvd hpq
    refine Kernel.dvd_setGcd fun n hn ↦ ?_
    have hpn : 0 < (K ^ (p + n)) a b := by
      rw [pow_add, Matrix.mul_apply]
      exact (mul_pos hpa hn.2).trans_le (single_le_sum
        (fun w _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hI.nonneg p a w)
          (Matrix.pow_apply_nonneg hI.nonneg n w b)) (mem_univ b))
    have hpnq : p + n + q ∈ stateReturnSet K a :=
      ⟨by have := hn.1; omega, hmul_pos a b hpn hqb⟩
    have hd_pnq : statePeriod K a ∣ p + n + q := Kernel.setGcd_dvd hpnq
    have hrew : p + n + q = (p + q) + n := by omega
    rw [hrew] at hd_pnq
    exact (Nat.dvd_add_right hd_pq).mp hd_pnq
  exact Nat.dvd_antisymm (hdvd s t) (hdvd t s)

section Measurable

variable [MeasurableSpace S] [MeasurableSingletonClass S]

/-- The finite state return-time set coincides identically with the general-state
small-set return-time set of the singleton `{s}` with respect to `Measure.dirac s`. -/
theorem stateReturnSet_eq_returnTimeSet {K : Matrix S S ℝ} (hK : ∀ s, K s ∈ simplex S) (s : S) :
    stateReturnSet K s = Kernel.returnTimeSet (toKernel hK) {s} (Measure.dirac s) := by
  ext n
  simp only [stateReturnSet, Kernel.returnTimeSet, mem_ofPred_eq, mem_singleton_iff]
  constructor
  · rintro ⟨hn, hpos⟩
    let a : ℝ≥0 := ⟨(K ^ n) s s, hpos.le⟩
    refine ⟨hn, a, by exact_mod_cast hpos, fun x' hx' ↦ ?_⟩
    rw [hx']
    refine Measure.le_intro fun A hA _ ↦ ?_
    simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hA]
    by_cases hsA : s ∈ A
    · simp only [indicator_of_mem hsA, Pi.one_apply, mul_one]
      have hsing : ((toKernel hK) ^ n) s {s} = ENNReal.ofReal ((K ^ n) s s) :=
        kernel_power_singleton hK n s s
      calc (a : ℝ≥0∞)
          = ENNReal.ofReal ((K ^ n) s s) := (ENNReal.ofReal_eq_coe_nnreal hpos.le).symm
        _ = ((toKernel hK) ^ n) s {s} := hsing.symm
        _ ≤ ((toKernel hK) ^ n) s A := measure_mono (singleton_subset_iff.mpr hsA)
    · simp only [indicator_of_notMem hsA, mul_zero, zero_le]
  · rintro ⟨hn, α, hα, hmin⟩
    refine ⟨hn, ?_⟩
    have hle := hmin s rfl {s}
    rw [kernel_power_singleton hK n s s] at hle
    simp only [Measure.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ (measurableSet_singleton s), indicator_of_mem (mem_singleton s),
      Pi.one_apply, mul_one] at hle
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal ((K ^ n) s s) :=
      (show (0 : ℝ≥0∞) < α by exact_mod_cast hα).trans_le hle
    exact ENNReal.ofReal_pos.mp hpos

/-- Exact identification of the finite state period with the general-state small-set period. -/
theorem statePeriod_eq_smallSetPeriod {K : Matrix S S ℝ} (hK : ∀ s, K s ∈ simplex S) (s : S) :
    statePeriod K s = Kernel.smallSetPeriod (toKernel hK) {s} (Measure.dirac s) := by
  rw [statePeriod, Kernel.smallSetPeriod, stateReturnSet_eq_returnTimeSet hK s]

/-- **Exact `d`-cycle partition for every finite irreducible chain**
([meyntweedie2009], Section 5.4.3).
For `d = statePeriod K s₀`, the residue classes `D i = {t | ∃ n, n % d = i.val ∧ 0 < (K ^ n) s₀ t}`
form a strict `d`-cycle for `toKernel hK` that partitions `S` into `d` nonempty classes.
This differs from the general-state cyclic decomposition by specializing to finite stochastic
matrices where every singleton `{s}` is small and the residue classes partition `S` with no
null remainder. -/
@[main_result, cite meyntweedie2009 "Section 5.4.3, cyclic decomposition" (relation := adapted)]
theorem exists_exact_dCycle_of_irreducible {K : Matrix S S ℝ}
    (hK : ∀ s, K s ∈ simplex S) (hI : Matrix.IsIrreducible K) (s₀ : S) :
    let d := statePeriod K s₀
    let D : Fin d → Set S := fun i ↦ {t : S | ∃ n : ℕ, n % d = i.val ∧ 0 < (K ^ n) s₀ t}
    Kernel.IsDCycle (toKernel hK) d D ∧ (⋃ i : Fin d, D i = Set.univ) ∧
      ∀ i : Fin d, (D i).Nonempty := by
  have hne := stateReturnSet_nonempty_of_irreducible hI s₀
  set d := statePeriod K s₀
  have hdpos : 0 < d := Kernel.setGcd_pos (let ⟨n, hn⟩ := hne; ⟨n, hn, hn.1⟩)
  have : NeZero d := ⟨hdpos.ne'⟩
  let D : Fin d → Set S := fun i ↦ {t : S | ∃ n : ℕ, n % d = i.val ∧ 0 < (K ^ n) s₀ t}
  have hstep_pos {t u : S} {n : ℕ} (ht : 0 < (K ^ n) s₀ t) (htu : 0 < K t u) :
      0 < (K ^ (n + 1)) s₀ u := by
    rw [pow_succ, Matrix.mul_apply]
    exact (mul_pos ht htu).trans_le (single_le_sum
      (fun w _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hI.nonneg n s₀ w) (hI.nonneg w u))
      (mem_univ t))
  have hmod_unique {t : S} {m n : ℕ} (hm : 0 < (K ^ m) s₀ t) (hn : 0 < (K ^ n) s₀ t) :
      m % d = n % d := by
    obtain ⟨q, hq, hqt⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hI.nonneg).mp hI t s₀
    have hmul (k : ℕ) (hk : 0 < (K ^ k) s₀ t) : k + q ∈ stateReturnSet K s₀ := by
      refine ⟨by omega, ?_⟩
      rw [pow_add, Matrix.mul_apply]
      exact (mul_pos hk hqt).trans_le (single_le_sum
        (fun w _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hI.nonneg k s₀ w)
          (Matrix.pow_apply_nonneg hI.nonneg q w s₀)) (mem_univ t))
    have h1 : d ∣ m + q := Kernel.setGcd_dvd (hmul m hm)
    have h2 : d ∣ n + q := Kernel.setGcd_dvd (hmul n hn)
    have h1' : (m % d + q % d) % d = 0 := by
      have := Nat.mod_eq_zero_of_dvd h1
      rwa [Nat.add_mod] at this
    have h2' : (n % d + q % d) % d = 0 := by
      have := Nat.mod_eq_zero_of_dvd h2
      rwa [Nat.add_mod] at this
    have hm_lt : m % d < d := Nat.mod_lt m hdpos
    have hn_lt : n % d < d := Nat.mod_lt n hdpos
    have hq_lt : q % d < d := Nat.mod_lt q hdpos
    by_cases hmq : m % d + q % d < d
    · rw [Nat.mod_eq_of_lt hmq] at h1'
      have hm0 : m % d = 0 := by omega
      by_cases hnq : n % d + q % d < d
      · rw [Nat.mod_eq_of_lt hnq] at h2'; omega
      · have : (n % d + q % d) % d = n % d + q % d - d := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
    · have hm_eq : m % d + q % d = d := by
        have : (m % d + q % d) % d = m % d + q % d - d := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      by_cases hnq : n % d + q % d < d
      · rw [Nat.mod_eq_of_lt hnq] at h2'; omega
      · have : (n % d + q % d) % d = n % d + q % d - d := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
  have hdisj : Pairwise (fun i j : Fin d ↦ Disjoint (D i) (D j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    rintro t ⟨m, hm, hmp⟩ ⟨n, hn, hnp⟩
    exact hij (Fin.ext (hm.symm.trans ((hmod_unique hmp hnp).trans hn)))
  have hcover : ⋃ i : Fin d, D i = Set.univ := by
    ext t
    simp only [mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨n, _, hn⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hI.nonneg).mp hI s₀ t
    exact ⟨⟨n % d, Nat.mod_lt n hdpos⟩, n, rfl, hn⟩
  have hcycle : Kernel.IsDCycle (toKernel hK) d D := by
    refine ⟨hdpos, fun _ ↦ MeasurableSet.of_discrete, hdisj, ?_⟩
    intro i t ht
    obtain ⟨n, hnmod, hnpos⟩ := ht
    classical
    let nxt : Fin d := ⟨(i.val + 1) % d, Nat.mod_lt _ hdpos⟩
    have hmem_succ {u : S} (htu : 0 < K t u) : u ∈ D nxt := by
      refine ⟨n + 1, ?_, hstep_pos hnpos htu⟩
      dsimp [nxt]
      rw [Nat.add_mod, hnmod]
      simp
    have hsum : (toKernel hK) t (D nxt) =
        ∑ u : S, if u ∈ D nxt then ENNReal.ofReal (K t u) else 0 := by
      rw [show (toKernel hK) t (D nxt) =
          ∫⁻ u in D nxt, 1 ∂(toKernel hK) t by simp,
        ← lintegral_indicator MeasurableSet.of_discrete, lintegral_fintype]
      refine sum_congr rfl fun u _ ↦ ?_
      have hsing : (toKernel hK) t {u} = ENNReal.ofReal (K t u) := by
        simpa using kernel_power_singleton hK 1 t u
      rw [hsing]
      by_cases hu : u ∈ D nxt <;> simp [hu]
    rw [hsum]
    have heq : (∑ u : S, if u ∈ D nxt then ENNReal.ofReal (K t u) else 0) =
        ∑ u : S, ENNReal.ofReal (K t u) :=
      sum_congr rfl fun u _ ↦ by
        by_cases hu : u ∈ D nxt
        · simp [hu]
        · have hz : K t u = 0 :=
            le_antisymm (not_lt.mp fun hpos ↦ hu (hmem_succ hpos)) ((hK t).1 u)
          simp [hu, hz]
    rw [heq, ← ENNReal.ofReal_sum_of_nonneg (fun u _ ↦ (hK t).1 u), (hK t).2, ENNReal.ofReal_one]
  have hnonempty (i : Fin d) : (D i).Nonempty := by
    have hstep_from (k : ℕ) : ∃ u : S, 0 < (K ^ k) s₀ u := by
      have hp := matrix_power_rows_stochastic hK k s₀
      have hpos : 0 < ∑ u : S, (K ^ k) s₀ u := by rw [hp.2]; norm_num
      obtain ⟨u, _, hu⟩ := (sum_pos_iff_of_nonneg (fun u _ ↦ hp.1 u)).mp hpos
      exact ⟨u, hu⟩
    obtain ⟨u, hu⟩ := hstep_from i.val
    exact ⟨u, i.val, Nat.mod_eq_of_lt i.isLt, hu⟩
  exact ⟨hcycle, hcover, hnonempty⟩

/-- **Exact finite-chain aperiodicity equivalence** ([meyntweedie2009], Section 5.4.3).
For an irreducible finite stochastic matrix `K` and any reference state `s₀`, the following
are equivalent:
1. `statePeriod K s₀ = 1` (the `gcd` period is `1`),
2. `Matrix.IsPrimitive K`,
3. eventually every matrix power `K ^ n` is entrywise strictly positive,
4. `s₀` has two consecutive positive return times,
5. `toKernel hK` admits no strict `d`-cycle with `d ≥ 2` partitioning `S`.

This differs from the general-state characterization by including exact finite-matrix primitivity
(`Matrix.IsPrimitive`) and excluding null remainders outside the cyclic partition. -/
@[main_result, cite meyntweedie2009 "Section 5.4.3, finite periodic classification"
  (relation := adapted)]
theorem irreducible_aperiodic_tfae {K : Matrix S S ℝ}
    (hK : ∀ s, K s ∈ simplex S) (hI : Matrix.IsIrreducible K) (s₀ : S) :
    List.TFAE
      [statePeriod K s₀ = 1,
       Matrix.IsPrimitive K,
       ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ s t : S, 0 < (K ^ n) s t,
       ∃ n : ℕ, n ∈ stateReturnSet K s₀ ∧ n + 1 ∈ stateReturnSet K s₀,
       ∀ d : ℕ, ∀ D : Fin d → Set S,
         Kernel.IsDCycle (toKernel hK) d D → (⋃ i : Fin d, D i = Set.univ) → d = 1] := by
  have hret_tfae := Kernel.setGcd_eq_one_tfae
    (stateReturnSet_nonempty_of_irreducible hI s₀)
    (fun _ hn ↦ hn.1)
    (fun _ ha _ hb ↦ stateReturnSet_add_mem hI.nonneg s₀ ha hb)
  tfae_have 1 → 4 := (hret_tfae.out 1 3).mp
  tfae_have 4 → 1 := (hret_tfae.out 3 1).mp
  tfae_have 1 → 3 := fun h1 ↦ by
    obtain ⟨N₀, hN₀⟩ := (hret_tfae.out 1 2).mp h1
    choose a _ ha using (Matrix.isIrreducible_iff_exists_pow_pos hI.nonneg).mp hI
    let M := (univ : Finset (S × S)).sup fun p ↦ a p.1 p.2
    refine ⟨2 * M + N₀, fun n hn s t ↦ ?_⟩
    have ha1 : a s s₀ ≤ M := le_sup (f := fun p : S × S ↦ a p.1 p.2) (mem_univ (s, s₀))
    have ha2 : a s₀ t ≤ M := le_sup (f := fun p : S × S ↦ a p.1 p.2) (mem_univ (s₀, t))
    set r := n - a s s₀ - a s₀ t
    have hrN : N₀ ≤ r := by omega
    have hrpos : 0 < (K ^ r) s₀ s₀ := (hN₀ r hrN).2
    have hsplit : n = a s s₀ + r + a s₀ t := by omega
    rw [hsplit, pow_add, pow_add]
    have h1 : 0 < (K ^ a s s₀ * K ^ r) s s₀ := by
      rw [Matrix.mul_apply]
      exact (mul_pos (ha s s₀) hrpos).trans_le (Finset.single_le_sum
        (f := fun w ↦ (K ^ a s s₀) s w * (K ^ r) w s₀)
        (fun w _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hI.nonneg (a s s₀) s w)
          (Matrix.pow_apply_nonneg hI.nonneg r w s₀)) (Finset.mem_univ s₀))
    rw [Matrix.mul_apply]
    exact (mul_pos h1 (ha s₀ t)).trans_le (Finset.single_le_sum
      (f := fun w ↦ (K ^ a s s₀ * K ^ r) s w * (K ^ a s₀ t) w t)
      (fun w _ ↦ mul_nonneg (by
          rw [← pow_add]; exact Matrix.pow_apply_nonneg hI.nonneg (a s s₀ + r) s w)
        (Matrix.pow_apply_nonneg hI.nonneg (a s₀ t) w t)) (Finset.mem_univ s₀))
  tfae_have 3 → 2 := fun ⟨N, hN⟩ ↦ ⟨hI.nonneg, N + 1, Nat.succ_pos N, hN (N + 1) (Nat.le_succ N)⟩
  tfae_have 2 → 4 := fun hP ↦ by
    obtain ⟨N, hN, hpos⟩ := hP.exists_pos_pow
    have hsucc : 0 < (K ^ (N + 1)) s₀ s₀ := by
      have hp := matrix_power_rows_stochastic hK 1 s₀
      have hsum : 0 < ∑ u : S, (K ^ 1) s₀ u := by rw [hp.2]; norm_num
      obtain ⟨u, _, hu⟩ := (sum_pos_iff_of_nonneg (fun u _ ↦ hp.1 u)).mp hsum
      rw [show N + 1 = 1 + N by omega, pow_add, Matrix.mul_apply]
      exact (mul_pos hu (hpos u s₀)).trans_le (Finset.single_le_sum
        (f := fun w ↦ (K ^ 1) s₀ w * (K ^ N) w s₀)
        (fun w _ ↦ mul_nonneg (Matrix.pow_apply_nonneg hI.nonneg 1 s₀ w)
          (Matrix.pow_apply_nonneg hI.nonneg N w s₀)) (Finset.mem_univ u))
    exact ⟨N, ⟨hN, hpos s₀ s₀⟩, ⟨Nat.succ_pos N, hsucc⟩⟩
  tfae_have 5 → 1 := fun h5 ↦ by
    obtain ⟨hc, hcov, _⟩ := exists_exact_dCycle_of_irreducible hK hI s₀
    exact h5 _ _ hc hcov
  tfae_have 3 → 5 := fun ⟨N, hN⟩ d D hD hcov ↦ by
    have : NeZero d := ⟨hD.1.ne'⟩
    have hmem : s₀ ∈ ⋃ i : Fin d, D i := by rw [hcov]; trivial
    obtain ⟨i, hi⟩ := mem_iUnion.mp hmem
    by_contra hd1
    have hd2 : 2 ≤ d := by have := hD.1; omega
    have hndvd : ¬ d ∣ (N * d + 1) := by
      intro hdvd
      have : d ∣ 1 := (Nat.dvd_add_right (dvd_mul_left d N)).mp hdvd
      have := Nat.le_of_dvd (by norm_num) this
      omega
    have h0 := hD.pow_apply_self_eq_zero hndvd hi
    have hpos : (0 : ℝ≥0∞) < ((toKernel hK) ^ (N * d + 1)) s₀ (D i) := by
      have hle : ((toKernel hK) ^ (N * d + 1)) s₀ {s₀} ≤
          ((toKernel hK) ^ (N * d + 1)) s₀ (D i) :=
        measure_mono (singleton_subset_iff.mpr hi)
      rw [kernel_power_singleton hK] at hle
      have hge : N ≤ N * d + 1 := by
        calc N = N * 1 := by ring
          _ ≤ N * d := Nat.mul_le_mul_left N (by omega)
          _ ≤ N * d + 1 := Nat.le_succ _
      exact (ENNReal.ofReal_pos.mpr (hN (N * d + 1) hge s₀ s₀)).trans_le hle
    exact hpos.ne' h0
  tfae_finish

end Measurable

end OptimizationDynamics.FiniteProbability
