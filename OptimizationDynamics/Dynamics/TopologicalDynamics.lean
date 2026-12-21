/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Sequences
import OptimizationDynamics.Meta.Provenance

/-!
# Discrete-time topological dynamics (`3.01`)

Formalizes discrete-time topological and metric dynamics for continuous maps `F : X → X`:
1. Discrete omega-limit set `discreteOmegaLimit F x`, closedness, compactness, invariance
   `F '' discreteOmegaLimit F x = discreteOmegaLimit F x` on compact Hausdorff spaces
   (`discreteOmegaLimit_invariance`), and metric convergence of orbits
   (`discreteOmegaLimit_tendsto_infDist_zero`).
2. Birkhoff minimal closed invariant subsets (`exists_minimalClosedInvariant`) via Zorn's lemma
   and Birkhoff recurrence (`birkhoff_recurrence`, `[birkhoff1927]`).
3. Nonwandering set `nonwanderingSet F`, Conley `ε`-chains `IsEpsChain`, and chain-recurrent
   set `chainRecurrentSet F`: closedness, forward invariance, and the hierarchy
   `discreteOmegaLimit F x ⊆ nonwanderingSet F ⊆ chainRecurrentSet F` (`[conley1978]`).
-/

@[expose] public section

open Filter Metric Set Topology

namespace OptimizationDynamics

section Topological

variable {X : Type*} [TopologicalSpace X]

/-- Discrete forward omega-limit set of `F : X → X` starting from `x : X`:
`⋂ N : ℕ, closure ((fun k ↦ F^[k] x) '' Ici N)`. -/
def discreteOmegaLimit (F : X → X) (x : X) : Set X :=
  ⋂ N : ℕ, closure ((fun k : ℕ ↦ F^[k] x) '' Ici N)

lemma isClosed_discreteOmegaLimit (F : X → X) (x : X) :
    IsClosed (discreteOmegaLimit F x) :=
  isClosed_iInter fun _ ↦ isClosed_closure

lemma mem_discreteOmegaLimit_iff {F : X → X} {x y : X} :
    y ∈ discreteOmegaLimit F x ↔ ∀ N : ℕ, ∀ U : Set X, y ∈ U → IsOpen U →
      ∃ n ≥ N, F^[n] x ∈ U := by
  simp only [discreteOmegaLimit, mem_iInter, _root_.mem_closure_iff]
  constructor
  · intro hy N U hyU hU
    obtain ⟨z, hzU, n, hn, rfl⟩ := hy N U hU hyU
    exact ⟨n, hn, hzU⟩
  · intro h N U hU hyU
    obtain ⟨n, hn, hFn⟩ := h N U hyU hU
    exact ⟨F^[n] x, hFn, n, hn, rfl⟩

lemma discreteOmegaLimit_subset_of_mapsTo {F : X → X} {K : Set X} {x : X}
    (hK : IsClosed K) (hKx : x ∈ K) (hmap : MapsTo F K K) :
    discreteOmegaLimit F x ⊆ K := by
  have horb : ∀ n : ℕ, F^[n] x ∈ K := fun n ↦ hmap.iterate n hKx
  intro y hy
  have hy0 := mem_iInter.mp hy 0
  exact hK.closure_subset (closure_mono (by rintro z ⟨n, -, rfl⟩; exact horb n) hy0)

lemma discreteOmegaLimit_nonempty_of_compact {F : X → X} {K : Set X} {x : X}
    (hK : IsCompact K) (hK_cl : IsClosed K) (hKx : x ∈ K) (hmap : MapsTo F K K) :
    (discreteOmegaLimit F x).Nonempty := by
  have horb : ∀ n : ℕ, F^[n] x ∈ K := fun n ↦ hmap.iterate n hKx
  have hcl0 : IsCompact (closure ((fun k : ℕ ↦ F^[k] x) '' Ici 0)) :=
    hK.of_isClosed_subset isClosed_closure (hK_cl.closure_subset_iff.mpr (by
      rintro z ⟨n, -, rfl⟩; exact horb n))
  refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun N ↦ closure ((fun k : ℕ ↦ F^[k] x) '' Ici N))
    (fun N ↦ closure_mono (image_mono (Ici_subset_Ici.mpr (Nat.le_succ N))))
    (fun N ↦ ⟨F^[N] x, subset_closure ⟨N, mem_Ici.mpr le_rfl, rfl⟩⟩) hcl0
    (fun _ ↦ isClosed_closure)

lemma discreteOmegaLimit_isCompact_of_compact {F : X → X} {K : Set X} {x : X}
    (hK : IsCompact K) (hK_cl : IsClosed K) (hKx : x ∈ K) (hmap : MapsTo F K K) :
    IsCompact (discreteOmegaLimit F x) :=
  hK.of_isClosed_subset (isClosed_discreteOmegaLimit F x)
    (discreteOmegaLimit_subset_of_mapsTo hK_cl hKx hmap)

lemma mapsTo_discreteOmegaLimit {F : X → X} (hF : Continuous F) (x : X) :
    MapsTo F (discreteOmegaLimit F x) (discreteOmegaLimit F x) := by
  intro y hy
  rw [mem_discreteOmegaLimit_iff] at hy ⊢
  intro N U hFyU hU
  obtain ⟨n, hn, hn_mem⟩ := hy N (F ⁻¹' U) hFyU (hU.preimage hF)
  refine ⟨n + 1, by omega, ?_⟩
  rw [Function.iterate_succ_apply']
  exact hn_mem

/-- **Discrete omega-limit invariance and compactness** ([birkhoff1927]).
For a continuous self-map `F : X → X` on a Hausdorff space preserving a compact closed set `K`,
the discrete omega-limit set `discreteOmegaLimit F x` (`x ∈ K`) is nonempty, compact, closed,
and strictly invariant: `F '' discreteOmegaLimit F x = discreteOmegaLimit F x`. -/
@[main_result, cite birkhoff1927
  "Chapter 7, Discrete omega-limit invariance on compact Hausdorff spaces"]
theorem discreteOmegaLimit_invariance [T2Space X] {F : X → X} (hF : Continuous F)
    {K : Set X} {x : X} (hK : IsCompact K) (hK_cl : IsClosed K) (hKx : x ∈ K)
    (hmap : MapsTo F K K) :
    (discreteOmegaLimit F x).Nonempty ∧
    IsCompact (discreteOmegaLimit F x) ∧
    IsClosed (discreteOmegaLimit F x) ∧
    F '' discreteOmegaLimit F x = discreteOmegaLimit F x := by
  refine ⟨discreteOmegaLimit_nonempty_of_compact hK hK_cl hKx hmap,
    discreteOmegaLimit_isCompact_of_compact hK hK_cl hKx hmap,
    isClosed_discreteOmegaLimit F x, Subset.antisymm (mapsTo_discreteOmegaLimit hF x).image_subset
    fun y hy ↦ ?_⟩
  let ℱ : Filter ℕ := atTop ⊓ 𝓟 (Ici 1) ⊓ comap (fun n ↦ F^[n] x) (𝓝 y)
  have hℱ_ne : ℱ.NeBot := by
    dsimp only [ℱ]
    rw [inf_comm, Filter.neBot_iff]
    intro hbot
    obtain ⟨V, hVy, S, hS, hVS⟩ := Filter.inf_eq_bot_iff.mp hbot
    obtain ⟨W, hWy, hWV⟩ := mem_comap.mp hVy
    obtain ⟨U, hUW, hU_op, hUy⟩ := _root_.mem_nhds_iff.mp hWy
    have hS1 : ∃ N ≥ 1, Ici N ⊆ S := by
      have hS' : S ∈ atTop ⊓ 𝓟 (Ici 1) := hS
      rw [mem_inf_principal] at hS'
      obtain ⟨N, hN⟩ := mem_atTop_sets.mp hS'
      exact ⟨max N 1, le_max_right _ _, fun k hk ↦
        hN k ((le_max_left N 1).trans hk) ((le_max_right N 1).trans hk)⟩
    obtain ⟨N, -, hNS⟩ := hS1
    obtain ⟨n, hn, hFn⟩ := mem_discreteOmegaLimit_iff.mp hy N U hUy hU_op
    have hfalse := Set.ext_iff.mp hVS n
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and] at hfalse
    exact hfalse (hWV (hUW hFn)) (hNS hn)
  have horb : ∀ n : ℕ, F^[n] x ∈ K := fun n ↦ hmap.iterate n hKx
  let 𝒢 : Filter X := Filter.map (fun n ↦ F^[n - 1] x) ℱ
  have : ℱ.NeBot := hℱ_ne
  have : 𝒢.NeBot := hℱ_ne.map _
  have h𝒢_le : 𝒢 ≤ 𝓟 K :=
    le_principal_iff.mpr (Filter.mem_map.mpr (Eventually.of_forall fun n ↦ horb (n - 1)))
  obtain ⟨z, -, hz_cl⟩ := hK.exists_clusterPt h𝒢_le
  have hz_om : z ∈ discreteOmegaLimit F x := by
    rw [mem_discreteOmegaLimit_iff]
    intro N U hzU hU
    have hV : (fun n ↦ F^[n - 1] x) '' Ici (N + 1) ∈ 𝒢 :=
      Filter.image_mem_map (mem_inf_of_left (mem_inf_of_left (Ici_mem_atTop (N + 1))))
    obtain ⟨w, hwU, m, hm, rfl⟩ := (clusterPt_iff_nonempty.mp hz_cl) (hU.mem_nhds hzU) hV
    exact ⟨m - 1, Nat.le_sub_of_add_le hm, hwU⟩
  have hF_cl : ClusterPt (F z) (Filter.map F 𝒢) :=
    hz_cl.map hF.continuousAt tendsto_map
  have h_map_le : Filter.map F 𝒢 ≤ 𝓝 y := by
    have h1 : Filter.map (fun n ↦ F (F^[n - 1] x)) ℱ ≤ 𝓝 y := by
      have h_eq : (fun n ↦ F (F^[n - 1] x)) =ᶠ[ℱ] (fun n ↦ F^[n] x) := by
        have hI1 : Ici 1 ∈ ℱ := mem_inf_of_left (mem_inf_of_right (mem_principal_self _))
        refine Filter.Eventually.mono hI1 fun n hn ↦ ?_
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
        simp [Function.iterate_succ_apply']
      exact (tendsto_comap.mono_left inf_le_right).congr' h_eq.symm
    simpa [𝒢, Filter.map_map, Function.comp_def] using h1
  have hFy : F z = y := eq_of_nhds_neBot (hF_cl.mono h_map_le)
  exact ⟨z, hz_om, hFy⟩

/-- A nonempty closed `F`-invariant set `M ⊆ X` is minimal if it contains no proper nonempty
closed `F`-invariant subset. -/
def IsMinimalClosedInvariant (F : X → X) (M : Set X) : Prop :=
  M.Nonempty ∧ IsClosed M ∧ MapsTo F M M ∧
    ∀ N : Set X, N.Nonempty → IsClosed N → MapsTo F N N → N ⊆ M → N = M

/-- **Birkhoff minimal closed invariant set existence** ([birkhoff1927]).
Every nonempty compact closed `F`-invariant subset `K ⊆ X` contains a minimal nonempty
closed `F`-invariant subset `M ⊆ K` (proved via Zorn's lemma). -/
@[main_result, cite birkhoff1927
  "Chapter 7, Existence of minimal closed invariant subsets via Zorn's lemma"]
theorem exists_minimalClosedInvariant {F : X → X}
    {K : Set X} (hK : IsCompact K) (hK_ne : K.Nonempty) (hK_cl : IsClosed K)
    (hmap : MapsTo F K K) :
    ∃ M ⊆ K, IsMinimalClosedInvariant F M := by
  let S : Set (Set X) := {N : Set X | N ⊆ K ∧ N.Nonempty ∧ IsClosed N ∧ MapsTo F N N}
  have hzorn : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ lb ∈ S, ∀ s ∈ c, lb ⊆ s := by
    intro c hcS hc_chain hc_ne
    have : Nonempty c := hc_ne.to_subtype
    have hdir : DirectedOn (· ⊇ ·) c := fun a ha b hb ↦ by
      rcases hc_chain.total ha hb with hab | hba
      · exact ⟨a, ha, subset_rfl, hab⟩
      · exact ⟨b, hb, hba, subset_rfl⟩
    have hsInter_ne : (⋂₀ c).Nonempty :=
      IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed hdir
        (fun s hs ↦ (hcS hs).2.1)
        (fun s hs ↦ hK.of_isClosed_subset (hcS hs).2.2.1 (hcS hs).1)
        (fun s hs ↦ (hcS hs).2.2.1)
    obtain ⟨s₀, hs₀⟩ := hc_ne
    refine ⟨⋂₀ c, ⟨(sInter_subset_of_mem hs₀).trans (hcS hs₀).1, hsInter_ne,
      isClosed_sInter fun s hs ↦ (hcS hs).2.2.1, fun x hx s hs ↦
        (hcS hs).2.2.2 (hx s hs)⟩, fun s hs ↦ sInter_subset_of_mem hs⟩
  obtain ⟨M, hMK, hM_min⟩ := zorn_superset_nonempty S hzorn K ⟨Subset.rfl, hK_ne, hK_cl, hmap⟩
  refine ⟨M, hMK, hM_min.prop.2.1, hM_min.prop.2.2.1, hM_min.prop.2.2.2, ?_⟩
  intro N hN_ne hN_cl hN_map hNM
  exact hM_min.eq_of_subset ⟨hNM.trans hMK, hN_ne, hN_cl, hN_map⟩ hNM

/-- **Birkhoff recurrence theorem** ([birkhoff1927]).
For any continuous `F : X → X` on a Hausdorff space:
1. Every point `x` in a compact minimal closed `F`-invariant set `M` satisfies
   `discreteOmegaLimit F x = M` and hence is Birkhoff recurrent (`x ∈ discreteOmegaLimit F x`).
2. Every nonempty compact closed `F`-invariant set `K` contains a Birkhoff recurrent point. -/
@[main_result, cite birkhoff1927
  "Chapter 7, Birkhoff recurrence theorem in compact Hausdorff systems"]
theorem birkhoff_recurrence [T2Space X] {F : X → X} (hF : Continuous F) :
    (∀ {M : Set X}, IsCompact M → IsMinimalClosedInvariant F M →
      ∀ x ∈ M, discreteOmegaLimit F x = M ∧ x ∈ discreteOmegaLimit F x) ∧
    (∀ {K : Set X}, IsCompact K → K.Nonempty → IsClosed K → MapsTo F K K →
      ∃ x ∈ K, x ∈ discreteOmegaLimit F x) := by
  have h1 : ∀ {M : Set X}, IsCompact M → IsMinimalClosedInvariant F M →
      ∀ x ∈ M, discreteOmegaLimit F x = M ∧ x ∈ discreteOmegaLimit F x := by
    intro M hM_comp hM_min x hxM
    have h_inv := discreteOmegaLimit_invariance hF hM_comp hM_min.2.1 hxM hM_min.2.2.1
    have h_eq : discreteOmegaLimit F x = M := hM_min.2.2.2 (discreteOmegaLimit F x)
      h_inv.1 h_inv.2.2.1 (mapsTo_discreteOmegaLimit hF x)
      (discreteOmegaLimit_subset_of_mapsTo hM_min.2.1 hxM hM_min.2.2.1)
    exact ⟨h_eq, h_eq ▸ hxM⟩
  refine ⟨h1, fun hK hK_ne hK_cl hmap ↦ ?_⟩
  obtain ⟨M, hMK, hM_min⟩ := exists_minimalClosedInvariant hK hK_ne hK_cl hmap
  obtain ⟨x, hxM⟩ := hM_min.1
  exact ⟨x, hMK hxM, (h1 (hK.of_isClosed_subset hM_min.2.1 hMK) hM_min x hxM).2⟩

/-- Nonwandering set of `F : X → X`: points `x` whose every open neighborhood `U` satisfies
`(U ∩ F^[n] ⁻¹' U).Nonempty` for some `n ≥ 1`. -/
def nonwanderingSet (F : X → X) : Set X :=
  {x : X | ∀ U : Set X, x ∈ U → IsOpen U → ∃ n ≥ 1, ∃ y ∈ U, F^[n] y ∈ U}

lemma isClosed_nonwanderingSet (F : X → X) : IsClosed (nonwanderingSet F) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  simp only [mem_compl_iff, nonwanderingSet, mem_ofPred_eq, not_forall, not_exists, not_and] at hx
  obtain ⟨U, hxU, hU_op, hdisj⟩ := hx
  refine Filter.mem_of_superset (hU_op.mem_nhds hxU) fun z hzU hzw ↦ ?_
  obtain ⟨n, hn, y, hyU, hFyU⟩ := hzw U hzU hU_op
  exact hdisj n hn y hyU hFyU

lemma discreteOmegaLimit_subset_nonwanderingSet (F : X → X) (x : X) :
    discreteOmegaLimit F x ⊆ nonwanderingSet F := by
  intro y hy U hyU hU
  rw [mem_discreteOmegaLimit_iff] at hy
  obtain ⟨m₁, -, hm₁⟩ := hy 0 U hyU hU
  obtain ⟨m₂, hm₂, hm₂_mem⟩ := hy (m₁ + 1) U hyU hU
  refine ⟨m₂ - m₁, by omega, F^[m₁] x, hm₁, ?_⟩
  rw [← Function.iterate_add_apply, show m₂ - m₁ + m₁ = m₂ by omega]
  exact hm₂_mem

end Topological

section Metric

variable {X : Type*} [MetricSpace X]

/-- Metric convergence of discrete orbits to the omega-limit set on compact invariant sets:
`Metric.infDist (F^[n] x) (discreteOmegaLimit F x) → 0`. -/
theorem discreteOmegaLimit_tendsto_infDist_zero {F : X → X}
    {K : Set X} {x : X} (hK : IsCompact K) (hKx : x ∈ K)
    (hmap : MapsTo F K K) :
    Tendsto (fun n : ℕ ↦ Metric.infDist (F^[n] x) (discreteOmegaLimit F x)) atTop (𝓝 0) := by
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have horb : ∀ n : ℕ, F^[n] x ∈ K := fun n ↦ hmap.iterate n hKx
  have hseq : ∀ k : ℕ, ∃ n ≥ k, ε ≤ Metric.infDist (F^[n] x) (discreteOmegaLimit F x) :=
    fun k ↦ by
      obtain ⟨n, hn, hdist⟩ := hfreq k
      rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg] at hdist
      exact ⟨n, hn, hdist⟩
  choose n hn_ge hn_dist using hseq
  obtain ⟨y, -, φ, hφ_mono, hφ_lim⟩ := hK.isSeqCompact (fun k ↦ horb (n k))
  have hy_om : y ∈ discreteOmegaLimit F x := by
    rw [mem_discreteOmegaLimit_iff]
    intro N U hyU hU
    obtain ⟨r, hr, hr_ball⟩ := Metric.isOpen_iff.mp hU y hyU
    obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.mp hφ_lim r hr
    let k := max N K₁
    have hk_n : N ≤ n (φ k) := (le_max_left N K₁).trans
      ((hφ_mono.id_le k).trans (hn_ge (φ k)))
    exact ⟨n (φ k), hk_n, hr_ball (hK₁ k (le_max_right N K₁))⟩
  have hlim_inf : Tendsto (fun k ↦ Metric.infDist (F^[n (φ k)] x) (discreteOmegaLimit F x))
      atTop (𝓝 (Metric.infDist y (discreteOmegaLimit F x))) :=
    (Metric.continuous_infDist_pt (discreteOmegaLimit F x)).continuousAt.tendsto.comp hφ_lim
  rw [Metric.infDist_zero_of_mem hy_om] at hlim_inf
  have h_eps_le : ε ≤ 0 := ge_of_tendsto hlim_inf (Eventually.of_forall fun k ↦ hn_dist (φ k))
  linarith

/-- An `ε`-pseudo-orbit (`ε`-chain) of length `n ≥ 1` from `x` to `y` under `F : X → X`:
a finite sequence `c 0, ..., c n` with `c 0 = x`, `c n = y`, and `dist (F (c i)) (c (i + 1)) < ε`
for every `0 ≤ i < n`. -/
def IsEpsChain (F : X → X) (ε : ℝ) (x y : X) : Prop :=
  ∃ n ≥ 1, ∃ c : ℕ → X, c 0 = x ∧ c n = y ∧ ∀ i < n, dist (F (c i)) (c (i + 1)) < ε

/-- Conley chain-recurrent set of `F : X → X`: points `x` admitting an `ε`-chain from `x` to
itself for every `ε > 0`. -/
def chainRecurrentSet (F : X → X) : Set X :=
  {x : X | ∀ ε > 0, IsEpsChain F ε x x}

lemma isClosed_chainRecurrentSet {F : X → X} (hF : Continuous F) :
    IsClosed (chainRecurrentSet F) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro x hx
  simp only [mem_compl_iff, chainRecurrentSet, mem_ofPred_eq, not_forall] at hx
  obtain ⟨ε, hε, hno⟩ := hx
  obtain ⟨δ, hδ, hFδ⟩ := Metric.continuousAt_iff.mp (hF.continuousAt (x := x))
    (ε / 3) (by positivity)
  refine ⟨min δ (ε / 3), lt_min hδ (by positivity), fun z hz hzc ↦ hno ?_⟩
  obtain ⟨n, hn, c, hc0, hcn, hc_step⟩ := hzc (ε / 3) (by positivity)
  let c' : ℕ → X := fun i ↦ if i = 0 ∨ i = n then x else c i
  have hdistz : dist z x < min δ (ε / 3) := mem_ball.mp hz
  have hc0' : dist (c 0) x < min δ (ε / 3) := hc0 ▸ hdistz
  have hcn' : dist (c n) x < min δ (ε / 3) := hcn ▸ hdistz
  refine ⟨n, hn, c', by simp [c'], by simp [c'], fun i hi ↦ ?_⟩
  by_cases hi0 : i = 0 <;> by_cases hin : i + 1 = n
  · subst i
    have h1 : n = 1 := by omega
    dsimp only [c']
    rw [ite_eq_left (by simp), ite_eq_left (by simp [hin])]
    calc dist (F x) x ≤ dist (F x) (F (c 0)) + (dist (F (c 0)) (c n) + dist (c n) x) :=
          (dist_triangle _ _ _).trans (add_le_add le_rfl (dist_triangle _ _ _))
      _ < ε / 3 + (ε / 3 + ε / 3) := by
          refine add_lt_add ?_ (add_lt_add ?_ (hcn'.trans_le (min_le_right _ _)))
          · rw [dist_comm]; exact hFδ (hc0'.trans_le (min_le_left _ _))
          · simpa [h1] using hc_step 0 (by omega)
      _ = ε := by ring
  · subst i
    dsimp only [c']
    rw [ite_eq_left (by simp), ite_eq_right (by omega)]
    calc dist (F x) (c (0 + 1)) ≤ dist (F x) (F (c 0)) + dist (F (c 0)) (c (0 + 1)) :=
          dist_triangle _ _ _
      _ < ε / 3 + ε / 3 := add_lt_add
          (by rw [dist_comm]; exact hFδ (hc0'.trans_le (min_le_left _ _))) (hc_step 0 hi)
      _ < ε := by linarith
  · dsimp only [c']
    rw [ite_eq_right (by omega), ite_eq_left (by simp [hin])]
    calc dist (F (c i)) x ≤ dist (F (c i)) (c n) + dist (c n) x := dist_triangle _ _ _
      _ < ε / 3 + ε / 3 :=
          add_lt_add (by rw [← hin]; exact hc_step i hi) (hcn'.trans_le (min_le_right _ _))
      _ < ε := by linarith
  · dsimp only [c']
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact (hc_step i hi).trans (by linarith)

lemma mapsTo_chainRecurrentSet {F : X → X} (hF : Continuous F) :
    MapsTo F (chainRecurrentSet F) (chainRecurrentSet F) := by
  intro x hx ε hε
  obtain ⟨δ₁, hδ₁, hF₁⟩ := Metric.continuousAt_iff.mp (hF.continuousAt (x := x))
    (ε / 2) (by positivity)
  obtain ⟨δ₂, hδ₂, hF₂⟩ := Metric.continuousAt_iff.mp (hF.continuousAt (x := F x))
    (ε / 2) (by positivity)
  let δ := min δ₁ (min δ₂ (ε / 2))
  obtain ⟨n, hn, c, hc0, hcn, hc_step⟩ := hx δ (lt_min hδ₁ (lt_min hδ₂ (by positivity)))
  let c' : ℕ → X := fun i ↦ if i = 0 ∨ i = n then F x else c (i + 1)
  refine ⟨n, hn, c', by simp [c'], by simp [c'], fun i hi ↦ ?_⟩
  by_cases hi0 : i = 0 <;> by_cases hin : i + 1 = n
  · subst i
    have hn1 : n = 1 := by omega
    dsimp only [c']
    rw [ite_eq_left (by simp), ite_eq_left (by simp [hin])]
    have hstep0 := hc_step 0 (by omega)
    rw [hc0, show 0 + 1 = n from hn1.symm, hcn] at hstep0
    exact (hF₁ (hstep0.trans_le (min_le_left _ _))).trans (by linarith)
  · subst i
    dsimp only [c']
    rw [ite_eq_left (by simp), ite_eq_right (by omega)]
    have hstep0 := hc_step 0 hn
    have hstep1 := hc_step 1 (by omega)
    rw [hc0, dist_comm] at hstep0
    calc dist (F (F x)) (c (0 + 1 + 1))
        ≤ dist (F (F x)) (F (c 1)) + dist (F (c 1)) (c (1 + 1)) := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add
          (by
            rw [dist_comm]
            exact hF₂ (hstep0.trans_le ((min_le_right _ _).trans (min_le_left _ _))))
          (hstep1.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      _ = ε := by ring
  · dsimp only [c']
    rw [ite_eq_right (by omega), ite_eq_left (by simp [hin])]
    have hc_eq : c (i + 1) = x := by rw [hin, hcn]
    rw [hc_eq, dist_self]
    exact hε
  · dsimp only [c']
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    exact (hc_step (i + 1) (by omega)).trans_le
      (((min_le_right _ _).trans (min_le_right _ _)).trans (by linarith))

lemma nonwanderingSet_subset_chainRecurrentSet {F : X → X} (hF : Continuous F) :
    nonwanderingSet F ⊆ chainRecurrentSet F := by
  intro x hx ε hε
  obtain ⟨δ, hδ, hFδ⟩ := Metric.continuousAt_iff.mp (hF.continuousAt (x := x))
    (ε / 2) (by positivity)
  let r := min δ (ε / 2)
  have hr : 0 < r := lt_min hδ (by positivity)
  obtain ⟨n, hn, y, hy, hFny⟩ := hx (ball x r) (mem_ball_self hr) isOpen_ball
  let c : ℕ → X := fun i ↦ if i = 0 ∨ i = n then x else F^[i] y
  refine ⟨n, hn, c, by simp [c], by simp [c], fun i hi ↦ ?_⟩
  by_cases hi0 : i = 0 <;> by_cases hin : i + 1 = n
  · subst i
    have hn1 : n = 1 := by omega
    dsimp only [c]
    rw [ite_eq_left (by simp), ite_eq_left (by simp [hin])]
    rw [hn1, Function.iterate_one] at hFny
    calc dist (F x) x ≤ dist (F x) (F y) + dist (F y) x := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add
          (by rw [dist_comm]; exact hFδ ((mem_ball.mp hy).trans_le (min_le_left _ _)))
          ((mem_ball.mp hFny).trans_le (min_le_right _ _))
      _ = ε := by ring
  · subst i
    dsimp only [c]
    rw [ite_eq_left (by simp), ite_eq_right (by omega)]
    rw [Function.iterate_one, dist_comm]
    exact (hFδ ((mem_ball.mp hy).trans_le (min_le_left _ _))).trans (by linarith)
  · dsimp only [c]
    rw [ite_eq_right (by omega), ite_eq_left (by simp [hin])]
    rw [← Function.iterate_succ_apply' F i y, Nat.succ_eq_add_one, hin]
    exact (mem_ball.mp hFny).trans_le ((min_le_right _ _).trans (by linarith))
  · dsimp only [c]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [← Function.iterate_succ_apply' F i y, dist_self]
    exact hε

/-- **Conley chain-recurrent hierarchy and invariance** ([conley1978]).
For any continuous self-map `F : X → X` on a metric space:
1. The chain-recurrent set `chainRecurrentSet F` is closed and positively `F`-invariant.
2. For every `x : X`, `discreteOmegaLimit F x ⊆ nonwanderingSet F ⊆ chainRecurrentSet F`. -/
@[main_result, cite conley1978
  "Chapter 2, Chain recurrence, closedness, invariance, and limit-set containment"]
theorem chainRecurrentSet_invariance_hierarchy {F : X → X} (hF : Continuous F) (x : X) :
    IsClosed (chainRecurrentSet F) ∧
    MapsTo F (chainRecurrentSet F) (chainRecurrentSet F) ∧
    discreteOmegaLimit F x ⊆ nonwanderingSet F ∧
    nonwanderingSet F ⊆ chainRecurrentSet F :=
  ⟨isClosed_chainRecurrentSet hF, mapsTo_chainRecurrentSet hF,
   discreteOmegaLimit_subset_nonwanderingSet F x, nonwanderingSet_subset_chainRecurrentSet hF⟩

end Metric

end OptimizationDynamics
