/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import OptimizationDynamics.Foundations.Analysis.Normed.Module.EberleinSmulian

/-!
# Eberlein–Šmulian converse and Krein–Šmulian theorem (`2.08`)

Closes the remaining `2.08` gaps on arbitrary real Banach spaces (`[CompleteSpace E]`):

* **Eberlein's theorem (`WeakSpace.isCompact_of_isSeqCompact`)** and the full
  **Eberlein–Šmulian equivalence (`WeakSpace.isCompact_iff_isSeqCompact`)** (`[whitley1967]`):
  every weakly sequentially compact subset of a real Banach space is weakly compact, proved via
  Whitley's finite-norming construction (`Submodule.exists_finset_norming`), Mazur's theorem
  (`Convex.isClosed_toWeakSpace_image`), and `NormedSpace.isCompact_closure_of_isBounded`.
* **Krein–Šmulian theorem (`WeakDual.isClosed_of_isClosed_inter_closedBall`)** (`[krein1940]`):
  in an arbitrary real Banach space, a convex subset of `WeakDual ℝ E` is weak-star closed iff
  its intersection with every closed dual ball is weak-star closed.
  (Separable weak-star sequential compactness `WeakDual.isSeqCompact_closedBall` is already in
  mathlib.)
-/

@[expose] public section

open Bornology Filter Function Set Topology TopologicalSpace

section EberleinConverse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private structure WhitleyState (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : Set (WeakSpace ℝ E)) (y : WeakDual ℝ (StrongDual ℝ E)) (n : ℕ) where
  xs : ℕ → E
  Fs : ℕ → Finset (StrongDual ℝ E)
  mem_S : ∀ k < n, xs k ∈ toWeakSpace ℝ E ⁻¹' S
  norm_le : ∀ k < n, ∀ f ∈ Fs k, ‖f‖ ≤ 1
  norming : ∀ k < n, ∀ z ∈ Submodule.span ℝ (insert (WeakDual.toStrongDual y)
      (Set.range (fun j : Fin k ↦ NormedSpace.inclusionInDoubleDual ℝ E (xs j)))),
    ∃ f ∈ Fs k, ‖z‖ ≤ 2 * ‖z f‖
  close : ∀ k < n, ∀ j ≤ k, ∀ f ∈ Fs j,
    |WeakDual.toStrongDual y f - f (xs k)| < 1 / ((k : ℝ) + 1)

private noncomputable def whitleyStep
    {S : Set (WeakSpace ℝ E)} {y : WeakDual ℝ (StrongDual ℝ E)}
    (hy : y ∈ closure (NormedSpace.inclusionInDoubleDualWeak ℝ E '' S))
    (n : ℕ) (st : WhitleyState E S y n) : WhitleyState E S y (n + 1) := by
  classical
  let A : Set (StrongDual ℝ (StrongDual ℝ E)) :=
    insert (WeakDual.toStrongDual y)
      (Set.range (fun j : Fin n ↦ NormedSpace.inclusionInDoubleDual ℝ E (st.xs j)))
  let V : Submodule ℝ (StrongDual ℝ (StrongDual ℝ E)) := Submodule.span ℝ A
  have hAfin : A.Finite := (Set.finite_range _).insert _
  haveI : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ hAfin
  have hex_Fn := Submodule.exists_finset_norming (𝕜 := ℝ) V
  let Fn : Finset (StrongDual ℝ E) := hex_Fn.choose
  have hFn_norm : ∀ f ∈ Fn, ‖f‖ ≤ 1 := hex_Fn.choose_spec.1
  have hFn_norming : ∀ z ∈ V, ∃ f ∈ Fn, ‖z‖ ≤ 2 * ‖z f‖ := hex_Fn.choose_spec.2
  let G : Finset (StrongDual ℝ E) :=
    Fn ∪ Finset.biUnion (Finset.range n) st.Fs
  let U : Set (WeakDual ℝ (StrongDual ℝ E)) :=
    ⋂ f ∈ G, {z | |z f - y f| < 1 / ((n : ℝ) + 1)}
  have hU_open : IsOpen U := isOpen_biInter_finset fun f _ ↦ by
    have hcont : Continuous (fun z : WeakDual ℝ (StrongDual ℝ E) ↦ |z f - y f|) :=
      ((WeakBilin.eval_continuous (topDualPairing ℝ (StrongDual ℝ E)) f).sub
        continuous_const).abs
    exact isOpen_lt hcont continuous_const
  have hyU : y ∈ U := mem_biInter fun f _ ↦ by
    change |y f - y f| < 1 / ((n : ℝ) + 1)
    simp only [sub_self, abs_zero]
    positivity
  have hex_z := mem_closure_iff.mp hy U hU_open hyU
  let z : WeakDual ℝ (StrongDual ℝ E) := hex_z.choose
  have hzU : z ∈ U := hex_z.choose_spec.1
  have hz_mem : z ∈ NormedSpace.inclusionInDoubleDualWeak ℝ E '' S := hex_z.choose_spec.2
  let w : WeakSpace ℝ E := hz_mem.choose
  have hwS : w ∈ S := hz_mem.choose_spec.1
  have hwz : NormedSpace.inclusionInDoubleDualWeak ℝ E w = z := hz_mem.choose_spec.2
  let xn : E := (toWeakSpace ℝ E).symm w
  have hxnS : xn ∈ toWeakSpace ℝ E ⁻¹' S := by simpa [xn] using hwS
  have hbound : ∀ f ∈ G, |WeakDual.toStrongDual y f - f xn| < 1 / ((n : ℝ) + 1) := by
    intro f hf
    have hfz := mem_iInter₂.mp hzU f hf
    have hfeq : z f = f xn := by
      rw [← hwz]
      rfl
    have hyeq : y f = WeakDual.toStrongDual y f := rfl
    change |z f - y f| < 1 / ((n : ℝ) + 1) at hfz
    rw [hfeq, hyeq, abs_sub_comm] at hfz
    exact hfz
  let xs' := Function.update st.xs n xn
  let Fs' := Function.update st.Fs n Fn
  refine ⟨xs', Fs', ?_, ?_, ?_, ?_⟩
  · intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · simp only [xs', Function.update_of_ne hlt.ne]
      exact st.mem_S k hlt
    · simp only [xs', Function.update_self]
      exact hxnS
  · intro k hk f hf
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · simp only [Fs', Function.update_of_ne hlt.ne] at hf
      exact st.norm_le k hlt f hf
    · simp only [Fs', Function.update_self] at hf
      exact hFn_norm f hf
  · intro k hk z' hz'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · have hset : insert (WeakDual.toStrongDual y)
          (Set.range (fun j : Fin k ↦ NormedSpace.inclusionInDoubleDual ℝ E (xs' j))) =
          insert (WeakDual.toStrongDual y)
            (Set.range (fun j : Fin k ↦ NormedSpace.inclusionInDoubleDual ℝ E (st.xs j))) := by
        congr 1
        ext u
        simp only [mem_range]
        refine exists_congr fun j ↦ ?_
        simp [xs', Function.update_of_ne (j.isLt.trans hlt).ne]
      have hz'' : z' ∈ Submodule.span ℝ (insert (WeakDual.toStrongDual y)
          (Set.range (fun j : Fin k ↦ NormedSpace.inclusionInDoubleDual ℝ E (st.xs j)))) := by
        rwa [← hset]
      obtain ⟨f, hf, hzf⟩ := st.norming k hlt z' hz''
      refine ⟨f, ?_, hzf⟩
      simpa [Fs', Function.update_of_ne hlt.ne] using hf
    · have hset : insert (WeakDual.toStrongDual y)
          (Set.range (fun j : Fin k ↦ NormedSpace.inclusionInDoubleDual ℝ E (xs' j))) = A := by
        dsimp only [A]
        congr 1
        ext u
        simp only [mem_range]
        refine exists_congr fun j ↦ ?_
        simp [xs', Function.update_of_ne j.isLt.ne]
      have hz'' : z' ∈ V := by
        dsimp only [V]
        rw [← hset]
        exact hz'
      obtain ⟨f, hf, hzf⟩ := hFn_norming z' hz''
      refine ⟨f, ?_, hzf⟩
      simpa [Fs', Function.update_self] using hf
  · intro k hk j hjk f hf
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · have hjn : j ≠ n := (lt_of_le_of_lt hjk hlt).ne
      simp only [xs', Function.update_of_ne hlt.ne]
      simp only [Fs', Function.update_of_ne hjn] at hf
      exact st.close k hlt j hjk f hf
    · simp only [xs', Function.update_self]
      rcases lt_or_eq_of_le hjk with hjn | rfl
      · simp only [Fs', Function.update_of_ne hjn.ne] at hf
        exact hbound f (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hjn, hf⟩))
      · simp only [Fs', Function.update_self] at hf
        exact hbound f (Finset.mem_union_left _ hf)

private noncomputable def whitleySeq
    {S : Set (WeakSpace ℝ E)} {y : WeakDual ℝ (StrongDual ℝ E)}
    (hy : y ∈ closure (NormedSpace.inclusionInDoubleDualWeak ℝ E '' S)) :
    ∀ n : ℕ, WhitleyState E S y n
  | 0 => ⟨fun _ ↦ 0, fun _ ↦ ∅, fun _ h ↦ absurd h (Nat.not_lt_zero _),
      fun _ h ↦ absurd h (Nat.not_lt_zero _), fun _ h ↦ absurd h (Nat.not_lt_zero _),
      fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => whitleyStep hy n (whitleySeq hy n)

private lemma whitleySeq_xs_stable
    {S : Set (WeakSpace ℝ E)} {y : WeakDual ℝ (StrongDual ℝ E)}
    (hy : y ∈ closure (NormedSpace.inclusionInDoubleDualWeak ℝ E '' S))
    {k m : ℕ} (hkm : k < m) :
    (whitleySeq hy m).xs k = (whitleySeq hy (k + 1)).xs k := by
  induction m with
  | zero => exact absurd hkm (Nat.not_lt_zero _)
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hkm with hlt | rfl
    · have h1 : (whitleySeq hy (m + 1)).xs k = (whitleySeq hy m).xs k := by
        change (whitleyStep hy m (whitleySeq hy m)).xs k = (whitleySeq hy m).xs k
        dsimp only [whitleyStep]
        exact Function.update_of_ne hlt.ne _ _
      exact h1.trans (ih hlt)
    · rfl

private lemma whitleySeq_Fs_stable
    {S : Set (WeakSpace ℝ E)} {y : WeakDual ℝ (StrongDual ℝ E)}
    (hy : y ∈ closure (NormedSpace.inclusionInDoubleDualWeak ℝ E '' S))
    {k m : ℕ} (hkm : k < m) :
    (whitleySeq hy m).Fs k = (whitleySeq hy (k + 1)).Fs k := by
  induction m with
  | zero => exact absurd hkm (Nat.not_lt_zero _)
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hkm with hlt | rfl
    · have h1 : (whitleySeq hy (m + 1)).Fs k = (whitleySeq hy m).Fs k := by
        change (whitleyStep hy m (whitleySeq hy m)).Fs k = (whitleySeq hy m).Fs k
        dsimp only [whitleyStep]
        exact Function.update_of_ne hlt.ne _ _
      exact h1.trans (ih hlt)
    · rfl

/-- **Eberlein's theorem** `[whitley1967]`: in a real normed space, every weakly sequentially
compact set is weakly compact. Proof follows Whitley's finite-norming argument
(`Submodule.exists_finset_norming`), Mazur's weak-closure theorem
(`Convex.isClosed_toWeakSpace_image`), and Banach–Alaoglu transfer
(`NormedSpace.isCompact_closure_of_isBounded`). -/
@[main_result, cite whitley1967 "Eberlein–Šmulian theorem (converse direction)"]
theorem WeakSpace.isCompact_of_isSeqCompact {S : Set (WeakSpace ℝ E)} (hS : IsSeqCompact S) :
    IsCompact S := by
  have hb : IsBounded (toWeakSpace ℝ E ⁻¹' S) := hS.isBounded_preimage_toWeakSpace
  have himg : closure (NormedSpace.inclusionInDoubleDualWeak ℝ E '' S) ⊆
      NormedSpace.inclusionInDoubleDualWeak ℝ E '' S := by
    intro y hy
    let x : ℕ → E := fun k ↦ (whitleySeq hy (k + 1)).xs k
    let F : ℕ → Finset (StrongDual ℝ E) := fun k ↦ (whitleySeq hy (k + 1)).Fs k
    have hx_mem : ∀ k, toWeakSpace ℝ E (x k) ∈ S := fun k ↦
      (whitleySeq hy (k + 1)).mem_S k (Nat.lt_succ_self k)
    obtain ⟨w, hwS, φ, hφ, hlim⟩ := hS (x := fun k ↦ toWeakSpace ℝ E (x k)) hx_mem
    let a : E := (toWeakSpace ℝ E).symm w
    have ha_mem : toWeakSpace ℝ E a ∈ S := by simpa [a] using hwS
    have ha_lim : Tendsto (fun n ↦ toWeakSpace ℝ E (x (φ n))) atTop (𝓝 (toWeakSpace ℝ E a)) := by
      change Tendsto ((fun k ↦ toWeakSpace ℝ E (x k)) ∘ φ) atTop (𝓝 (toWeakSpace ℝ E a))
      simpa [a] using hlim
    have hagree : ∀ N : ℕ, ∀ f ∈ F N, WeakDual.toStrongDual y f = f a := by
      intro N f hf
      have h1 : Tendsto (fun n ↦ f (x (φ n))) atTop (𝓝 (f a)) :=
        tendsto_toWeakSpace_iff.mp ha_lim f
      have h2 : Tendsto (fun n ↦ f (x (φ n))) atTop (𝓝 (WeakDual.toStrongDual y f)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
        refine ⟨max N M, fun n hn ↦ ?_⟩
        have hNn : N ≤ n := (le_max_left _ _).trans hn
        have hMn : M ≤ n := (le_max_right _ _).trans hn
        have hNφ : N ≤ φ n := hNn.trans (hφ.id_le n)
        have hclose := (whitleySeq hy (φ n + 1)).close (φ n) (Nat.lt_succ_self _) N hNφ f
          (by rwa [whitleySeq_Fs_stable hy (Nat.lt_succ_of_le hNφ)])
        have hxeq : (whitleySeq hy (φ n + 1)).xs (φ n) = x (φ n) := rfl
        rw [hxeq] at hclose
        have hdiv : 1 / ((φ n : ℝ) + 1) ≤ 1 / ((M : ℝ) + 1) := by
          gcongr
          exact_mod_cast hMn.trans (hφ.id_le n)
        rw [Real.dist_eq, abs_sub_comm]
        exact hclose.trans (hdiv.trans_lt hM)
      exact tendsto_nhds_unique h2 h1
    have ha_hull : a ∈ closure (convexHull ℝ (range x)) := by
      have hcl_weak : toWeakSpace ℝ E a ∈
          closure (toWeakSpace ℝ E '' closure (convexHull ℝ (range x))) := by
        rw [mem_closure_iff_nhds]
        intro U hU
        have hev := ha_lim.eventually hU
        obtain ⟨n, hn⟩ := hev.exists
        refine ⟨toWeakSpace ℝ E (x (φ n)), hn, x (φ n), ?_, rfl⟩
        exact subset_closure (subset_convexHull ℝ _ (mem_range_self (φ n)))
      have hcl : IsClosed (toWeakSpace ℝ E '' closure (convexHull ℝ (range x))) :=
        (convex_convexHull ℝ (range x)).closure.isClosed_toWeakSpace_image isClosed_closure
      rw [hcl.closure_eq] at hcl_weak
      obtain ⟨z, hz, hza⟩ := hcl_weak
      rwa [← (toWeakSpace ℝ E).injective hza]
    have hy_eq_a : WeakDual.toStrongDual y = NormedSpace.inclusionInDoubleDual ℝ E a := by
      rw [← sub_eq_zero, ← norm_le_zero_iff]
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      obtain ⟨u, hu_hull, hu_dist⟩ :=
        Metric.mem_closure_iff.mp ha_hull (ε / 4) (by positivity)
      rw [dist_eq_norm] at hu_dist
      have hu_span : ∃ N : ℕ, NormedSpace.inclusionInDoubleDual ℝ E u ∈
          Submodule.span ℝ (Set.range fun j : Fin N ↦
            NormedSpace.inclusionInDoubleDual ℝ E (x j)) := by
        have hlin : u ∈ Submodule.span ℝ (range x) :=
          convexHull_min Submodule.subset_span (Submodule.convex _) hu_hull
        rw [Finsupp.mem_span_range_iff_exists_finsupp] at hlin
        obtain ⟨c, rfl⟩ := hlin
        let N : ℕ := c.support.sup id + 1
        refine ⟨N, ?_⟩
        change (NormedSpace.inclusionInDoubleDual ℝ E) (∑ j ∈ c.support, c j • x j) ∈ _
        rw [map_sum]
        refine Submodule.sum_mem _ fun j hj ↦ ?_
        have hjN : j < N := Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)
        rw [map_smul]
        refine Submodule.smul_mem _ (c j) (Submodule.subset_span ⟨⟨j, hjN⟩, rfl⟩)
      obtain ⟨N, huN⟩ := hu_span
      let AN : Set (StrongDual ℝ (StrongDual ℝ E)) :=
        insert (WeakDual.toStrongDual y)
          (Set.range (fun j : Fin N ↦
            NormedSpace.inclusionInDoubleDual ℝ E ((whitleySeq hy (N + 1)).xs j)))
      have hdiff_mem : WeakDual.toStrongDual y - NormedSpace.inclusionInDoubleDual ℝ E u ∈
          Submodule.span ℝ AN := by
        refine Submodule.sub_mem _ (Submodule.subset_span (mem_insert _ _)) ?_
        refine Submodule.span_mono ?_ huN
        rintro _ ⟨j, rfl⟩
        have hxs : (whitleySeq hy (N + 1)).xs (j : ℕ) = x (j : ℕ) :=
          whitleySeq_xs_stable hy (Nat.lt_succ_of_lt j.isLt)
        exact mem_insert_of_mem _ ⟨j, by dsimp only; rw [hxs]⟩
      obtain ⟨f, hfN, hf_norming⟩ :=
        (whitleySeq hy (N + 1)).norming N (Nat.lt_succ_self N) _ hdiff_mem
      have hf_norm : ‖f‖ ≤ 1 := (whitleySeq hy (N + 1)).norm_le N (Nat.lt_succ_self N) f hfN
      have hf_agree : WeakDual.toStrongDual y f = f a := hagree N f hfN
      have h1 : ‖WeakDual.toStrongDual y - NormedSpace.inclusionInDoubleDual ℝ E u‖ ≤
          2 * (ε / 4) := by
        refine hf_norming.trans ?_
        have hval : ‖(WeakDual.toStrongDual y - NormedSpace.inclusionInDoubleDual ℝ E u) f‖ =
            |f (a - u)| := by
          have hsub : (WeakDual.toStrongDual y - NormedSpace.inclusionInDoubleDual ℝ E u) f =
              WeakDual.toStrongDual y f - f u := rfl
          rw [hsub, hf_agree, ← map_sub, Real.norm_eq_abs]
        rw [hval]
        have hle : |f (a - u)| ≤ ‖f‖ * ‖a - u‖ := by
          simpa only [Real.norm_eq_abs] using f.le_opNorm (a - u)
        have : ‖f‖ * ‖a - u‖ ≤ 1 * (ε / 4) :=
          mul_le_mul hf_norm hu_dist.le (norm_nonneg _) zero_le_one
        linarith
      have h2 : ‖NormedSpace.inclusionInDoubleDual ℝ E u -
          NormedSpace.inclusionInDoubleDual ℝ E a‖ = ‖u - a‖ := by
        rw [← map_sub]
        exact (NormedSpace.inclusionInDoubleDualLi ℝ (E := E)).norm_map (u - a)
      calc ‖WeakDual.toStrongDual y - NormedSpace.inclusionInDoubleDual ℝ E a‖
          ≤ ‖WeakDual.toStrongDual y - NormedSpace.inclusionInDoubleDual ℝ E u‖ +
              ‖NormedSpace.inclusionInDoubleDual ℝ E u -
                NormedSpace.inclusionInDoubleDual ℝ E a‖ := by
            rw [← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm]
            exact dist_triangle _ _ _
        _ ≤ 2 * (ε / 4) + ‖a - u‖ := by rw [h2, norm_sub_rev u a]; exact add_le_add h1 le_rfl
        _ ≤ 2 * (ε / 4) + ε / 4 := by gcongr
        _ ≤ ε := by linarith
    refine ⟨toWeakSpace ℝ E a, ha_mem, WeakDual.toStrongDual.injective ?_⟩
    ext f
    have hfa := congr($hy_eq_a f)
    exact hfa.symm
  have hrange : closure (NormedSpace.inclusionInDoubleDualWeak ℝ E '' S) ⊆
      Set.range (NormedSpace.inclusionInDoubleDualWeak ℝ E) :=
    himg.trans (image_subset_range _ _)
  have hcpt : IsCompact (closure S) := NormedSpace.isCompact_closure_of_isBounded ℝ E S hb hrange
  have hcl : S = closure S := by
    refine subset_antisymm subset_closure fun w hw ↦ ?_
    have hmem : NormedSpace.inclusionInDoubleDualWeak ℝ E w ∈
        closure (NormedSpace.inclusionInDoubleDualWeak ℝ E '' S) :=
      image_closure_subset_closure_image (NormedSpace.inclusionInDoubleDualWeak ℝ E).continuous
        (mem_image_of_mem _ hw)
    obtain ⟨w', hw'S, hw'_eq⟩ := himg hmem
    have hinj := (NormedSpace.isEmbedding_inclusionInDoubleDualWeak ℝ E).injective
    exact (hinj hw'_eq) ▸ hw'S
  rwa [hcl]

/-- **Eberlein–Šmulian theorem** `[whitley1967]`: in an arbitrary real normed space, a set is
weakly compact if and only if it is weakly sequentially compact. -/
@[main_result, cite whitley1967 "Eberlein–Šmulian equivalence in Banach spaces"]
theorem WeakSpace.isCompact_iff_isSeqCompact {S : Set (WeakSpace ℝ E)} :
    IsCompact S ↔ IsSeqCompact S :=
  ⟨WeakSpace.isSeqCompact_of_isCompact, WeakSpace.isCompact_of_isSeqCompact⟩

end EberleinConverse

section KreinSmulian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- `c₀` as the normed submodule of null sequences in `BoundedContinuousFunction ℕ ℝ`. -/
private def c0Submodule : Submodule ℝ (BoundedContinuousFunction ℕ ℝ) where
  carrier := {y | Tendsto y atTop (𝓝 0)}
  add_mem' {x y} hx hy := by
    change Tendsto (fun k ↦ x k + y k) atTop (𝓝 0)
    simpa only [add_zero] using hx.add hy
  zero_mem' := tendsto_const_nhds
  smul_mem' c {x} hx := by
    change Tendsto (fun k ↦ c * x k) atTop (𝓝 0)
    simpa only [mul_zero] using hx.const_mul c

private noncomputable def c0Basis (m : ℕ) : c0Submodule :=
  ⟨BoundedContinuousFunction.mkOfDiscrete (fun k ↦ if k = m then (1 : ℝ) else 0) 1 fun k j ↦ by
      rw [Real.dist_eq]
      split_ifs <;> norm_num,
    tendsto_atTop_of_eventually_const (i₀ := m + 1) fun k hk ↦ by
      change (if k = m then (1 : ℝ) else 0) = 0
      simp [Nat.ne_of_gt hk]⟩

private lemma c0Basis_apply (m k : ℕ) :
    (c0Basis m : BoundedContinuousFunction ℕ ℝ) k = if k = m then 1 else 0 := rfl

private lemma c0Submodule_norm_partial_sign (lam : ℕ → ℝ) (N : ℕ) :
    ‖∑ m ∈ Finset.range N, (if 0 ≤ lam m then (1 : ℝ) else -1) • c0Basis m‖ ≤ 1 := by
  rw [← Submodule.norm_coe]
  refine (BoundedContinuousFunction.norm_le zero_le_one).2 fun k ↦ ?_
  have hval : ((∑ m ∈ Finset.range N,
      (if 0 ≤ lam m then (1 : ℝ) else -1) • c0Basis m : c0Submodule) :
        BoundedContinuousFunction ℕ ℝ) k =
      if k < N then (if 0 ≤ lam k then (1 : ℝ) else -1) else 0 := by
    simp only [Submodule.coe_sum, Submodule.coe_smul, BoundedContinuousFunction.coe_sum,
      Finset.sum_apply]
    have hterm : ∀ m, ((if 0 ≤ lam m then (1 : ℝ) else -1) •
        (c0Basis m : BoundedContinuousFunction ℕ ℝ)) k =
        if k = m then (if 0 ≤ lam k then (1 : ℝ) else -1) else 0 := by
      intro m
      simp only [BoundedContinuousFunction.coe_smul, smul_eq_mul, c0Basis_apply]
      by_cases h : k = m
      · subst h; simp
      · simp [h]
    simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_range]
  rw [hval]
  split_ifs <;> norm_num

private lemma c0Submodule_tendsto_sum (y : c0Submodule) :
    Tendsto (fun N ↦ ∑ m ∈ Finset.range N, (y.1 m) • c0Basis m) atTop (𝓝 y) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlim : Tendsto (fun m ↦ ‖y.1 m‖) atTop (𝓝 0) := by
    simpa [Real.norm_eq_abs] using y.2.norm
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hlim) (ε / 2) (half_pos hε)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  rw [dist_comm, dist_eq_norm]
  have hnorm : ‖y - ∑ m ∈ Finset.range N, (y.1 m) • c0Basis m‖ ≤ ε / 2 := by
    rw [← Submodule.norm_coe]
    refine (BoundedContinuousFunction.norm_le (half_pos hε).le).2 fun k ↦ ?_
    have hval : ((y - ∑ m ∈ Finset.range N, (y.1 m) • c0Basis m : c0Submodule) :
          BoundedContinuousFunction ℕ ℝ) k = if k < N then 0 else y.1 k := by
      simp only [Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul,
        BoundedContinuousFunction.coe_sub, BoundedContinuousFunction.coe_sum]
      rw [Pi.sub_apply, Finset.sum_apply]
      have hterm : ∀ m, ((y.1 m) • (c0Basis m : BoundedContinuousFunction ℕ ℝ)) k =
          if k = m then y.1 k else 0 := by
        intro m
        simp only [BoundedContinuousFunction.coe_smul, smul_eq_mul, c0Basis_apply]
        by_cases h : k = m
        · subst h; simp
        · simp [h]
      simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_range]
      by_cases hk : k < N <;> simp [hk]
    rw [hval]
    split_ifs with hk
    · simp only [norm_zero]; positivity
    · have hkN₀ : N₀ ≤ k := hN.trans (Nat.le_of_not_lt hk)
      have hdist := hN₀ k hkN₀
      rw [Real.dist_eq, sub_zero, abs_norm] at hdist
      exact hdist.le
  exact hnorm.trans_lt (half_lt_self hε)

private structure KreinState (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : Set (WeakDual ℝ E)) (n : ℕ) where
  Fs : ℕ → Finset E
  norm_le : ∀ k < n, 0 < k → ∀ x ∈ Fs k, ‖x‖ ≤ 1 / (k : ℝ)
  disjoint_ball : ∀ k < n,
    ((C ∩ (WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 ((k : ℝ) + 1))) ∩
      ⋂ j ≤ k, ⋂ x ∈ Fs j, {f : WeakDual ℝ E | |f x| ≤ 1}) = ∅

private noncomputable def kreinStep
    {C : Set (WeakDual ℝ E)} (hC0 : (0 : WeakDual ℝ E) ∉ C)
    (hCball : ∀ r : ℝ, IsClosed (C ∩ (WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 r)))
    (n : ℕ) (st : KreinState E C n) : KreinState E C (n + 1) := by
  classical
  let K : Set (WeakDual ℝ E) :=
    (C ∩ (WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 ((n : ℝ) + 1))) ∩
      ⋂ j ∈ Finset.range n, ⋂ x ∈ st.Fs j, {f : WeakDual ℝ E | |f x| ≤ 1}
  have hKcl : IsClosed K := by
    refine (hCball ((n : ℝ) + 1)).inter ?_
    refine isClosed_biInter fun j _ ↦ isClosed_biInter fun x _ ↦ ?_
    exact isClosed_Iic.preimage (WeakBilin.eval_continuous (topDualPairing ℝ E) x).abs
  have hKcpt : IsCompact K :=
    (WeakDual.isCompact_closedBall (0 : StrongDual ℝ E) ((n : ℝ) + 1)).of_isClosed_subset
      hKcl fun _ h ↦ h.1.2
  let D : Set E := if n = 0 then univ else Metric.closedBall (0 : E) (1 / (n : ℝ))
  let U : E → Set (WeakDual ℝ E) := fun x ↦ {f | 1 < |f x|}
  have hU : ∀ x, IsOpen (U x) := fun x ↦
    isOpen_lt continuous_const (WeakBilin.eval_continuous (topDualPairing ℝ E) x).abs
  have hcov : K ⊆ ⋃ x ∈ D, U x := by
    intro f hf
    by_cases hn : n = 0
    · subst hn
      have hfne : WeakDual.toStrongDual f ≠ 0 := by
        intro h0
        apply hC0
        convert hf.1.1
        exact WeakDual.toStrongDual.injective h0.symm
      obtain ⟨x, hx⟩ := ContinuousLinearMap.exists_ne_zero hfne
      have hax : 0 < |f x| := abs_pos.mpr hx
      let t : ℝ := 2 / |f x|
      refine mem_iUnion₂.mpr ⟨t • x, by simp [D], ?_⟩
      change 1 < |f (t • x)|
      rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (by positivity : 0 < t)]
      have heq : 2 / |f x| * |f x| = 2 := by field_simp [hax.ne']
      linarith
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      have hnot_ball : ¬ ‖WeakDual.toStrongDual f‖ ≤ (m : ℝ) + 1 := by
        intro hnorm
        have hmem_m : f ∈ (C ∩ (WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 ((m : ℝ) + 1))) ∩
            ⋂ j ≤ m, ⋂ x ∈ st.Fs j, {f : WeakDual ℝ E | |f x| ≤ 1} := by
          refine ⟨⟨hf.1.1, by simpa using hnorm⟩, ?_⟩
          refine mem_iInter₂.mpr fun j hj ↦ ?_
          exact mem_iInter₂.mp hf.2 j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
        rw [st.disjoint_ball m (Nat.lt_succ_self m)] at hmem_m
        exact hmem_m
      have hlt_norm : ((m + 1 : ℕ) : ℝ) < ‖WeakDual.toStrongDual f‖ := by
        push_cast
        exact lt_of_not_ge hnot_ball
      have hex_y : ∃ y : E, ‖y‖ ≤ 1 ∧ ((m + 1 : ℕ) : ℝ) < |f y| := by
        by_contra! hle
        have hop : ‖WeakDual.toStrongDual f‖ ≤ ((m + 1 : ℕ) : ℝ) :=
          ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun y hy ↦ by
            change |(f : E → ℝ) y| ≤ ((m + 1 : ℕ) : ℝ)
            exact hle y hy.le
        linarith
      obtain ⟨y, hy1, hfy⟩ := hex_y
      let r : ℝ := 1 / ((m + 1 : ℕ) : ℝ)
      have hr_pos : 0 < r := by positivity
      refine mem_iUnion₂.mpr ⟨r • y, ?_, ?_⟩
      · have hmemD : ‖r • y‖ ≤ 1 / ((m : ℝ) + 1) := by
          rw [norm_smul, Real.norm_of_nonneg hr_pos.le]
          have hreq : r = 1 / ((m : ℝ) + 1) := by push_cast [r]; rfl
          rw [hreq]
          calc (1 / ((m : ℝ) + 1)) * ‖y‖ ≤ (1 / ((m : ℝ) + 1)) * 1 := by gcongr
            _ = 1 / ((m : ℝ) + 1) := mul_one _
        simpa [D] using hmemD
      · change 1 < |f (r • y)|
        rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos hr_pos]
        have hr_eq : r * ((m + 1 : ℕ) : ℝ) = 1 := by dsimp only [r]; field_simp
        nlinarith
  have hex_fin := hKcpt.elim_finite_subcover_image (fun x _ ↦ hU x) hcov
  let t : Set E := hex_fin.choose
  have htD : t ⊆ D := hex_fin.choose_spec.1
  have ht_fin : t.Finite := hex_fin.choose_spec.2.1
  have htcov : K ⊆ ⋃ x ∈ t, U x := hex_fin.choose_spec.2.2
  let Fn : Finset E := ht_fin.toFinset
  let Fs' := Function.update st.Fs n Fn
  refine ⟨Fs', ?_, ?_⟩
  · intro k hk hkpos x hx
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · simp only [Fs', Function.update_of_ne hlt.ne] at hx
      exact st.norm_le k hlt hkpos x hx
    · have hxFn : x ∈ Fn := by
        simpa only [Fs', Function.update_self] using hx
      have hxt : x ∈ t := ht_fin.mem_toFinset.mp hxFn
      have hxD : x ∈ D := htD hxt
      simpa [D, hkpos.ne'] using hxD
  · intro k hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
    · convert st.disjoint_ball k hlt using 2
      ext f
      simp only [mem_iInter]
      refine forall₂_congr fun j hj ↦ ?_
      have hjn : j ≠ n := (lt_of_le_of_lt hj hlt).ne
      simp [Fs', Function.update_of_ne hjn]
    · rw [eq_empty_iff_forall_notMem]
      intro f hf
      have hfK : f ∈ K := by
        refine ⟨hf.1, mem_iInter₂.mpr fun j hj ↦ ?_⟩
        have hjn : j ≤ k := Nat.le_of_lt (Finset.mem_range.mp hj)
        have hmem := mem_iInter₂.mp hf.2 j hjn
        simpa [Fs', Function.update_of_ne (Finset.mem_range.mp hj).ne] using hmem
      obtain ⟨x, hx, hfx⟩ := mem_iUnion₂.mp (htcov hfK)
      have hxFn : x ∈ Fs' k := by
        simpa only [Fs', Function.update_self] using ht_fin.mem_toFinset.mpr hx
      have hle1 : |f x| ≤ 1 :=
        mem_iInter₂.mp (mem_iInter₂.mp hf.2 k le_rfl) x hxFn
      exact not_lt_of_ge hle1 hfx

private noncomputable def kreinSeq
    {C : Set (WeakDual ℝ E)} (hC0 : (0 : WeakDual ℝ E) ∉ C)
    (hCball : ∀ r : ℝ, IsClosed (C ∩ (WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 r))) :
    ∀ n : ℕ, KreinState E C n
  | 0 => ⟨fun _ ↦ ∅, fun _ h ↦ absurd h (Nat.not_lt_zero _), fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => kreinStep hC0 hCball n (kreinSeq hC0 hCball n)

omit [CompleteSpace E] in
private lemma kreinSeq_stable
    {C : Set (WeakDual ℝ E)} (hC0 : (0 : WeakDual ℝ E) ∉ C)
    (hCball : ∀ r : ℝ, IsClosed (C ∩ (WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 r)))
    {k m : ℕ} (hkm : k < m) :
    (kreinSeq hC0 hCball m).Fs k = (kreinSeq hC0 hCball (k + 1)).Fs k := by
  induction m with
  | zero => exact absurd hkm (Nat.not_lt_zero _)
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hkm with hlt | rfl
    · have h1 : (kreinSeq hC0 hCball (m + 1)).Fs k = (kreinSeq hC0 hCball m).Fs k := by
        change (kreinStep hC0 hCball m (kreinSeq hC0 hCball m)).Fs k = _
        dsimp only [kreinStep]
        exact Function.update_of_ne hlt.ne _ _
      exact h1.trans (ih hlt)
    · rfl

private lemma isClosed_of_zero_notMem_of_isClosed_inter_closedBall {C : Set (WeakDual ℝ E)}
    (hconv : Convex ℝ C) (hC0 : (0 : WeakDual ℝ E) ∉ C)
    (hball : ∀ r : ℝ, IsClosed (C ∩ (WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 r))) :
    (0 : WeakDual ℝ E) ∉ closure C := by
  classical
  rcases C.eq_empty_or_nonempty with rfl | _
  · simp
  let F : ℕ → Finset E := fun k ↦ (kreinSeq hC0 hball (k + 1)).Fs k
  let a : ℕ → E := fun m ↦
    match (F m.unpair.1).toList[m.unpair.2]? with
    | some x => x
    | none => 0
  have ha_norm : ∀ k, 0 < k → ∀ x ∈ F k, ‖x‖ ≤ 1 / (k : ℝ) := fun k hk x hx ↦
    (kreinSeq hC0 hball (k + 1)).norm_le k (Nat.lt_succ_self k) hk x hx
  have ha_tendsto : Tendsto a atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    let bad : Finset ℕ := (Finset.range (N + 2)).biUnion fun k ↦
      (Finset.range (F k).toList.length).image fun i ↦ Nat.pair k i
    refine ⟨bad.sup id + 1, fun m hm ↦ ?_⟩
    have hm_not : m ∉ bad := fun hmem ↦ by
      have hle : m ≤ bad.sup id := Finset.le_sup (f := id) hmem
      omega
    rw [dist_zero_right]
    dsimp only [a]
    cases hmatch : (F m.unpair.1).toList[m.unpair.2]? with
    | none => simpa using hε
    | some x =>
      have hxF : x ∈ F m.unpair.1 :=
        Finset.mem_toList.mp (List.mem_of_getElem? hmatch)
      have hm_gt : N + 2 ≤ m.unpair.1 := by
        by_contra hlt
        rw [not_le] at hlt
        have hi_lt : m.unpair.2 < (F m.unpair.1).toList.length :=
          (List.getElem?_eq_some_iff.mp hmatch).1
        apply hm_not
        refine Finset.mem_biUnion.mpr ⟨m.unpair.1, Finset.mem_range.mpr hlt, ?_⟩
        exact Finset.mem_image.mpr ⟨m.unpair.2, Finset.mem_range.mpr hi_lt, Nat.pair_unpair m⟩
      have hkpos : 0 < m.unpair.1 := by omega
      have h1 : ‖x‖ ≤ 1 / (m.unpair.1 : ℝ) := ha_norm m.unpair.1 hkpos x hxF
      have h2 : 1 / (m.unpair.1 : ℝ) ≤ 1 / ((N : ℝ) + 1) := by
        gcongr
        exact_mod_cast (by omega : N + 1 ≤ m.unpair.1)
      exact h1.trans_lt (h2.trans_lt hN)
  obtain ⟨R, hR⟩ := (Metric.isBounded_range_of_tendsto a ha_tendsto).exists_norm_le
  have ha_le : ∀ m, ‖a m‖ ≤ R := fun m ↦ hR _ (mem_range_self m)
  let evalMap : WeakDual ℝ E →ₗ[ℝ] c0Submodule :=
    { toFun := fun f ↦
        ⟨BoundedContinuousFunction.mkOfDiscrete (fun m ↦ f (a m))
            (2 * ‖WeakDual.toStrongDual f‖ * max R 0) fun m j ↦ by
          rw [Real.dist_eq, ← map_sub]
          calc |(WeakDual.toStrongDual f) (a m - a j)|
              ≤ ‖WeakDual.toStrongDual f‖ * ‖a m - a j‖ := by
                simpa only [Real.norm_eq_abs] using (WeakDual.toStrongDual f).le_opNorm _
            _ ≤ ‖WeakDual.toStrongDual f‖ * (‖a m‖ + ‖a j‖) := by gcongr; exact norm_sub_le _ _
            _ ≤ ‖WeakDual.toStrongDual f‖ * (max R 0 + max R 0) := by
              gcongr
              · exact (ha_le m).trans (le_max_left _ _)
              · exact (ha_le j).trans (le_max_left _ _)
            _ = 2 * ‖WeakDual.toStrongDual f‖ * max R 0 := by ring,
          by
            have h0 : Tendsto (fun m ↦ (WeakDual.toStrongDual f) (a m)) atTop (𝓝 0) := by
              change Tendsto ((WeakDual.toStrongDual f) ∘ a) atTop (𝓝 0)
              simpa only [map_zero] using (WeakDual.toStrongDual f).continuous.tendsto 0 |>.comp
                ha_tendsto
            exact h0⟩
      map_add' := fun f g ↦ by ext m; rfl
      map_smul' := fun c f ↦ by ext m; rfl }
  have hdisj : Disjoint (Metric.ball (0 : c0Submodule) 1) (evalMap '' C) := by
    rw [Set.disjoint_left]
    rintro _ hy ⟨f, hfC, rfl⟩
    rw [Metric.mem_ball, dist_zero_right] at hy
    let n : ℕ := Nat.floor ‖WeakDual.toStrongDual f‖
    have hfn : ‖WeakDual.toStrongDual f‖ ≤ (n : ℝ) + 1 := (Nat.lt_floor_add_one _).le
    have hmem : f ∈ C ∩ (WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 ((n : ℝ) + 1)) :=
      ⟨hfC, by simpa using hfn⟩
    have hnot : f ∉ ⋂ j ≤ n, ⋂ x ∈ (kreinSeq hC0 hball (n + 1)).Fs j,
        {g : WeakDual ℝ E | |g x| ≤ 1} := by
      intro hinter
      have hbad : f ∈ (C ∩ (WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 ((n : ℝ) + 1))) ∩
          ⋂ j ≤ n, ⋂ x ∈ (kreinSeq hC0 hball (n + 1)).Fs j, {g : WeakDual ℝ E | |g x| ≤ 1} :=
        ⟨hmem, hinter⟩
      rw [(kreinSeq hC0 hball (n + 1)).disjoint_ball n (Nat.lt_succ_self n)] at hbad
      exact hbad
    simp only [mem_iInter, not_forall] at hnot
    obtain ⟨j, hjn, x, hxFs, hfx_not⟩ := hnot
    have hfx : 1 < |f x| := lt_of_not_ge (fun hle ↦ hfx_not hle)
    have hxFj : x ∈ F j := by
      have hj_lt : j < n + 1 := Nat.lt_succ_of_le hjn
      have heq := kreinSeq_stable hC0 hball hj_lt
      simpa [F, ← heq] using hxFs
    obtain ⟨i, hget⟩ := List.mem_iff_getElem?.mp ((Finset.mem_toList (s := F j)).mpr hxFj)
    let m : ℕ := Nat.pair j i
    have ham : a m = x := by
      dsimp only [a, m]
      rw [Nat.unpair_pair, hget]
    have hle : |f x| ≤ ‖evalMap f‖ := by
      rw [← ham]
      exact (BoundedContinuousFunction.norm_coe_le_norm (evalMap f).1 m)
    linarith
  obtain ⟨ψ, u, hu_ball, hu_img⟩ :=
    geometric_hahn_banach_open (convex_ball (0 : c0Submodule) 1) Metric.isOpen_ball
      (hconv.linear_image evalMap) hdisj
  have hu_pos : 0 < u := by
    have h0 := hu_ball (0 : c0Submodule) (Metric.mem_ball_self zero_lt_one)
    simpa only [map_zero] using h0
  let lam : ℕ → ℝ := fun m ↦ ψ (c0Basis m)
  have hsum_abs : Summable (fun m ↦ |lam m|) := by
    refine summable_of_sum_range_le (fun _ ↦ abs_nonneg _) (c := ‖ψ‖) fun N ↦ ?_
    let sN : c0Submodule := ∑ m ∈ Finset.range N, (if 0 ≤ lam m then (1 : ℝ) else -1) • c0Basis m
    have hψs : ψ sN = ∑ m ∈ Finset.range N, |lam m| := by
      simp only [sN, map_sum, map_smul, smul_eq_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs with hm
      · simp [lam, abs_of_nonneg hm]
      · simp [lam, abs_of_neg (lt_of_not_ge hm)]
    calc ∑ m ∈ Finset.range N, |lam m|
        = ψ sN := hψs.symm
      _ ≤ ‖ψ‖ * ‖sN‖ := (le_abs_self _).trans (ψ.le_opNorm sN)
      _ ≤ ‖ψ‖ * 1 := by gcongr; exact c0Submodule_norm_partial_sign lam N
      _ = ‖ψ‖ := mul_one _
  have hsum_vec : Summable (fun m ↦ lam m • a m) := by
    refine Summable.of_norm_bounded (hsum_abs.mul_left R) fun m ↦ ?_
    rw [norm_smul, Real.norm_eq_abs, mul_comm R |lam m|]
    exact mul_le_mul_of_nonneg_left (ha_le m) (abs_nonneg _)
  let xStar : E := ∑' m, lam m • a m
  have hsep : ∀ f ∈ C, u ≤ f xStar := by
    intro f hfC
    have hf_lim : Tendsto (fun N ↦ ∑ m ∈ Finset.range N, lam m * f (a m)) atTop
        (𝓝 (ψ (evalMap f))) := by
      have hsum_f := (ψ.continuous.tendsto (evalMap f)).comp (c0Submodule_tendsto_sum (evalMap f))
      refine hsum_f.congr fun N ↦ ?_
      change ψ (∑ m ∈ Finset.range N, ((evalMap f).1 m) • c0Basis m) =
        ∑ m ∈ Finset.range N, lam m * f (a m)
      simp only [map_sum, map_smul, smul_eq_mul, lam]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [mul_comm]
      rfl
    have hf_val : Tendsto (fun N ↦ ∑ m ∈ Finset.range N, lam m * f (a m)) atTop (𝓝 (f xStar)) := by
      have hts := ((WeakDual.toStrongDual f).continuous.tendsto xStar).comp
        hsum_vec.hasSum.tendsto_sum_nat
      refine hts.congr fun N ↦ ?_
      simp only [Function.comp_apply, map_sum, map_smul, smul_eq_mul]
      rfl
    have heq : f xStar = ψ (evalMap f) := tendsto_nhds_unique hf_val hf_lim
    rw [heq]
    exact hu_img (evalMap f) (mem_image_of_mem _ hfC)
  let U : Set (WeakDual ℝ E) := {f : WeakDual ℝ E | f xStar < u}
  have hU_open : IsOpen U :=
    isOpen_lt (WeakBilin.eval_continuous (topDualPairing ℝ E) xStar) continuous_const
  have h0U : (0 : WeakDual ℝ E) ∈ U := by
    change (0 : ℝ) < u
    exact hu_pos
  intro h0cl
  obtain ⟨f, hfU, hfC⟩ := mem_closure_iff.mp h0cl U hU_open h0U
  exact not_lt_of_ge (hsep f hfC) hfU

/-- **Krein–Šmulian theorem** `[krein1940]`: in an arbitrary real Banach space
(`[CompleteSpace E]`), a convex subset of `WeakDual ℝ E` is weak-star closed if and only if its
intersection with every closed dual ball is weak-star closed. -/
@[main_result, cite krein1940 "Krein–Šmulian theorem on weak-star closed convex sets"]
theorem WeakDual.isClosed_of_isClosed_inter_closedBall {C : Set (WeakDual ℝ E)}
    (hconv : Convex ℝ C)
    (hball : ∀ r : ℝ, IsClosed (C ∩ (WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 r))) :
    IsClosed C := by
  rw [← closure_subset_iff_isClosed]
  intro f₀ hf₀cl
  by_contra hf₀C
  let shift : WeakDual ℝ E ≃ₜ WeakDual ℝ E := Homeomorph.subRight f₀
  let C' : Set (WeakDual ℝ E) := (fun f ↦ -f₀ + f) '' C
  have hC'conv : Convex ℝ C' := hconv.translate (-f₀)
  have hC'0 : (0 : WeakDual ℝ E) ∉ C' := by
    rintro ⟨f, hfC, hfeq⟩
    have hfe : f = f₀ := by
      have := congrArg (fun g ↦ f₀ + g) hfeq
      simpa using this
    exact hf₀C (hfe ▸ hfC)
  have hC'ball : ∀ r : ℝ, IsClosed (C' ∩ (WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 r)) := by
    intro r
    have hpre : C' ∩ (WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 r) =
        shift '' (C ∩ (WeakDual.toStrongDual ⁻¹'
          Metric.closedBall (WeakDual.toStrongDual f₀) r)) := by
      ext f
      simp only [C', shift, Homeomorph.subRight_apply, mem_inter_iff, mem_image, mem_preimage,
        Metric.mem_closedBall, dist_eq_norm]
      constructor
      · rintro ⟨⟨g, hgC, rfl⟩, hg⟩
        refine ⟨g, ⟨hgC, ?_⟩, by abel⟩
        simpa [sub_eq_neg_add] using hg
      · rintro ⟨g, ⟨hgC, hg⟩, rfl⟩
        refine ⟨⟨g, hgC, by abel⟩, ?_⟩
        simpa [sub_eq_neg_add] using hg
    rw [hpre, shift.isClosed_image]
    have hsub : C ∩ (WeakDual.toStrongDual ⁻¹' Metric.closedBall (WeakDual.toStrongDual f₀) r) =
        (C ∩ (WeakDual.toStrongDual ⁻¹' Metric.closedBall 0 (r + ‖WeakDual.toStrongDual f₀‖))) ∩
          (WeakDual.toStrongDual ⁻¹' Metric.closedBall (WeakDual.toStrongDual f₀) r) := by
      ext f
      simp only [mem_inter_iff, mem_preimage, Metric.mem_closedBall, dist_zero_right]
      refine ⟨fun ⟨hfC, hfr⟩ ↦ ⟨⟨hfC, ?_⟩, hfr⟩, fun ⟨⟨hfC, _⟩, hfr⟩ ↦ ⟨hfC, hfr⟩⟩
      calc ‖WeakDual.toStrongDual f‖
          = ‖(WeakDual.toStrongDual f - WeakDual.toStrongDual f₀) + WeakDual.toStrongDual f₀‖ := by
            abel_nf
        _ ≤ ‖WeakDual.toStrongDual f - WeakDual.toStrongDual f₀‖ + ‖WeakDual.toStrongDual f₀‖ :=
            norm_add_le _ _
        _ ≤ r + ‖WeakDual.toStrongDual f₀‖ := by gcongr; simpa [dist_eq_norm] using hfr
    rw [hsub]
    refine (hball _).inter ?_
    exact (WeakDual.isCompact_closedBall (WeakDual.toStrongDual f₀) r).isClosed
  have h0_not_cl : (0 : WeakDual ℝ E) ∉ closure C' :=
    isClosed_of_zero_notMem_of_isClosed_inter_closedBall hC'conv hC'0 hC'ball
  have hmem : shift f₀ ∈ closure (shift '' C) :=
    image_closure_subset_closure_image shift.continuous (mem_image_of_mem shift hf₀cl)
  have hC'eq : shift '' C = C' := by
    ext f; simp [shift, C', sub_eq_neg_add]
  rw [hC'eq] at hmem
  exact h0_not_cl (by simpa [shift] using hmem)

end KreinSmulian
