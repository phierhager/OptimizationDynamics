/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Supermodular
import OptimizationDynamics.Meta.Provenance

/-!
# Supermodular Games on Incomplete Lattices and Best-Response Dynamics (`10.17`)

Extends `OptimizationDynamics.Game.Supermodular` with:

1. **Iterated extremal best-response dynamics & rationalizability** (`[milgrom1990]`,
   `[topkis1998]`):
   - `lowerBRIter` / `upperBRIter`: ascending and descending extremal best-response chains on
     arbitrary complete lattices (no finite dimension, `Fintype`, or Euclidean space).
   - `lowerBRIter_mono`, `upperBRIter_antitone`, and `br_iter_brackets_nash`: monotonicity and
     bracketing of every pure Nash equilibrium at every iteration `n : ℕ`.
   - `br_iter_tendsto_extremal_nash`: convergence of `lowerBRIter` and `upperBRIter` to the exact
     least and greatest pure Nash equilibria in any order-topological complete lattice (including
     compact order intervals in ordered Banach lattices such as `ℓ^p` and `L^p`).
   - `supermodular_rationalizable_bracketed`: every strategy profile surviving `n` rounds of
     iterated elimination of strictly dominated strategies (`SurvivesIESDS`) satisfies
     `lowerBRIter n ≤ x ≤ upperBRIter n`.
2. **Conditionally complete (incomplete) lattice Tarski equilibria & comparative statics**:
   - `exists_least_greatest_nash_order_interval`: least and greatest pure Nash equilibria on
     nonempty closed order intervals `Icc (a i) (b i)` in arbitrary `ConditionallyCompleteLattice`
     spaces (no global `⊥`/`⊤` required).
   - `interval_comparative_statics_least_greatest`: monotone comparative statics for extremal
     Nash equilibria over arbitrary parameter preorders `Θ` and order-interval strategy spaces.
-/

@[expose] public section

open Filter Set Topology

namespace OptimizationDynamics.Game

section IteratedBestResponse

variable {ι : Type*} [DecidableEq ι] {E : ι → Type*} [∀ i, CompleteLattice (E i)]

/-- Least best-response operator `x ↦ (fun i ↦ sInf (G.bestResponseSet i x))`. -/
noncomputable def brInfOp (G : Game ι E) (x : ∀ i, E i) : ∀ i, E i :=
  fun i ↦ sInf (G.bestResponseSet i x)

/-- Greatest best-response operator `x ↦ (fun i ↦ sSup (G.bestResponseSet i x))`. -/
noncomputable def brSupOp (G : Game ι E) (x : ∀ i, E i) : ∀ i, E i :=
  fun i ↦ sSup (G.bestResponseSet i x)

/-- Ascending extremal best-response sequence starting from `⊥`. -/
noncomputable def lowerBRIter (G : Game ι E) : ℕ → ∀ i, E i
  | 0 => ⊥
  | n + 1 => brInfOp G (lowerBRIter G n)

/-- Descending extremal best-response sequence starting from `⊤`. -/
noncomputable def upperBRIter (G : Game ι E) : ℕ → ∀ i, E i
  | 0 => ⊤
  | n + 1 => brSupOp G (upperBRIter G n)

private lemma brInfOp_mono {G : Game ι E} (hprof : ∀ i, G.strategies i = univ)
    (hsub : G.IsSubmodularInOwn) (hid : G.HasIncreasingDifferences)
    (hbr_inf : ∀ x i, sInf (G.bestResponseSet i x) ∈ G.bestResponseSet i x) :
    Monotone (brInfOp G) := by
  intro x x' hxx' i
  have huniv : ∀ z : ∀ j, E j, z ∈ G.profiles := fun z ↦
    G.mem_profiles.mpr fun j ↦ by rw [hprof j]; exact mem_univ _
  have hsl : ∀ j, IsSublattice (G.strategies j) := fun j ↦ by
    rw [hprof j]; exact isSublattice_univ
  have htop := (topkis_bestResponse_strongSetOrder hsl hsub hid (huniv x) (huniv x') hxx' i
    (hbr_inf x i) (hbr_inf x' i)).1
  exact le_trans (sInf_le htop) inf_le_right

private lemma brSupOp_mono {G : Game ι E} (hprof : ∀ i, G.strategies i = univ)
    (hsub : G.IsSubmodularInOwn) (hid : G.HasIncreasingDifferences)
    (hbr_sup : ∀ x i, sSup (G.bestResponseSet i x) ∈ G.bestResponseSet i x) :
    Monotone (brSupOp G) := by
  intro x x' hxx' i
  have huniv : ∀ z : ∀ j, E j, z ∈ G.profiles := fun z ↦
    G.mem_profiles.mpr fun j ↦ by rw [hprof j]; exact mem_univ _
  have hsl : ∀ j, IsSublattice (G.strategies j) := fun j ↦ by
    rw [hprof j]; exact isSublattice_univ
  have htop := (topkis_bestResponse_strongSetOrder hsl hsub hid (huniv x) (huniv x') hxx' i
    (hbr_sup x i) (hbr_sup x' i)).2
  exact le_trans le_sup_left (le_sSup htop)

/-- The ascending extremal best-response chain `lowerBRIter G` is monotone nondecreasing. -/
lemma lowerBRIter_mono {G : Game ι E} (hprof : ∀ i, G.strategies i = univ)
    (hsub : G.IsSubmodularInOwn) (hid : G.HasIncreasingDifferences)
    (hbr_inf : ∀ x i, sInf (G.bestResponseSet i x) ∈ G.bestResponseSet i x) :
    Monotone (lowerBRIter G) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  induction n with
  | zero => exact bot_le
  | succ k ih => exact brInfOp_mono hprof hsub hid hbr_inf ih

/-- The descending extremal best-response chain `upperBRIter G` is antitone nonincreasing. -/
lemma upperBRIter_antitone {G : Game ι E} (hprof : ∀ i, G.strategies i = univ)
    (hsub : G.IsSubmodularInOwn) (hid : G.HasIncreasingDifferences)
    (hbr_sup : ∀ x i, sSup (G.bestResponseSet i x) ∈ G.bestResponseSet i x) :
    Antitone (upperBRIter G) := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  induction n with
  | zero => exact le_top
  | succ k ih => exact brSupOp_mono hprof hsub hid hbr_sup ih

/-- **Bracketing of all pure Nash equilibria by iterated best-response chains** (`[milgrom1990]`):
on arbitrary complete lattices (with no finiteness, compactness, or Euclidean assumptions), every
pure Nash equilibrium `x` satisfies `lowerBRIter G n ≤ x ≤ upperBRIter G n` for all `n : ℕ`.
This statement differs from `[milgrom1990]` by proving the finite-iterate bracketing for arbitrary
complete-lattice profile spaces directly from Topkis strong-set-order monotonicity. -/
@[main_result, cite milgrom1990 "Theorem 5, iterated best-response bracketing"
  (relation := adapted)]
theorem br_iter_brackets_nash {G : Game ι E} (hprof : ∀ i, G.strategies i = univ)
    (hsub : G.IsSubmodularInOwn) (hid : G.HasIncreasingDifferences)
    (hbr_inf : ∀ x i, sInf (G.bestResponseSet i x) ∈ G.bestResponseSet i x)
    (hbr_sup : ∀ x i, sSup (G.bestResponseSet i x) ∈ G.bestResponseSet i x)
    {x : ∀ i, E i} (hx : G.IsNashEquilibrium x) :
    ∀ n : ℕ, lowerBRIter G n ≤ x ∧ x ≤ upperBRIter G n := by
  have hxBR : ∀ i, x i ∈ G.bestResponseSet i x := fun i ↦
    ⟨(G.mem_profiles.mp hx.1) i, fun y hy ↦ by
      change G.loss i (deviate x i (x i)) ≤ G.loss i (deviate x i y)
      rw [deviate_self]; exact hx.2 i y hy⟩
  have hinf_le : brInfOp G x ≤ x := fun i ↦ sInf_le (hxBR i)
  have hle_sup : x ≤ brSupOp G x := fun i ↦ le_sSup (hxBR i)
  intro n; induction n with
  | zero => exact ⟨bot_le, le_top⟩
  | succ k ih =>
    refine ⟨?_, ?_⟩
    · exact (brInfOp_mono hprof hsub hid hbr_inf ih.1).trans hinf_le
    · exact hle_sup.trans (brSupOp_mono hprof hsub hid hbr_sup ih.2)

/-- **Order-topological convergence of iterated best-response dynamics** (`[milgrom1990]`,
`[topkis1998]`): on any product of complete lattices equipped with topologies where bounded
monotone sequences converge to their `iSup`/`iInf` and losses are continuous, the ascending chain
`lowerBRIter G` converges to a pure Nash equilibrium `xMin`, the descending chain `upperBRIter G`
converges to a pure Nash equilibrium `xMax`, and `xMin ≤ x ≤ xMax` for every pure Nash equilibrium
`x` (so uniqueness `xMin = xMax` forces global convergence of every squeezed trajectory).
This statement differs from `[milgrom1990]` by abstracting topological lattice convergence to
arbitrary products of complete lattices with continuous losses. -/
@[main_result, cite milgrom1990 "Theorem 5, best-response dynamics convergence"
  (relation := adapted)]
theorem br_iter_tendsto_extremal_nash [∀ i, TopologicalSpace (E i)]
    {G : Game ι E} (hprof : ∀ i, G.strategies i = univ)
    (hsub : G.IsSubmodularInOwn) (hid : G.HasIncreasingDifferences)
    (hbr_inf : ∀ x i, sInf (G.bestResponseSet i x) ∈ G.bestResponseSet i x)
    (hbr_sup : ∀ x i, sSup (G.bestResponseSet i x) ∈ G.bestResponseSet i x)
    (hloss_cont : ∀ i, Continuous (G.loss i))
    (hsup_tendsto : ∀ (u : ℕ → ∀ i, E i), Monotone u → Tendsto u atTop (𝓝 (⨆ n, u n)))
    (hinf_tendsto : ∀ (u : ℕ → ∀ i, E i), Antitone u → Tendsto u atTop (𝓝 (⨅ n, u n))) :
    let xMin := ⨆ n, lowerBRIter G n
    let xMax := ⨅ n, upperBRIter G n
    Tendsto (lowerBRIter G) atTop (𝓝 xMin) ∧
      Tendsto (upperBRIter G) atTop (𝓝 xMax) ∧
      G.IsNashEquilibrium xMin ∧ G.IsNashEquilibrium xMax ∧
      ∀ x, G.IsNashEquilibrium x → xMin ≤ x ∧ x ≤ xMax := by
  intro xMin xMax
  have hmono := lowerBRIter_mono hprof hsub hid hbr_inf
  have hanti := upperBRIter_antitone hprof hsub hid hbr_sup
  have hlt := hsup_tendsto (lowerBRIter G) hmono
  have hut := hinf_tendsto (upperBRIter G) hanti
  have huniv : ∀ z : ∀ j, E j, z ∈ G.profiles := fun z ↦
    G.mem_profiles.mpr fun j ↦ by rw [hprof j]; exact mem_univ _
  have hcont_dev : ∀ (i : ι) (y : E i), Continuous (fun z : ∀ j, E j ↦ deviate z i y) :=
    fun i y ↦ continuous_pi fun j ↦ by
      by_cases hj : j = i
      · subst hj; simpa only [deviate_same] using continuous_const
      · simpa only [deviate_of_ne _ hj] using continuous_apply j
  have hxMin_ne : G.IsNashEquilibrium xMin := by
    refine ⟨huniv xMin, fun i y hy ↦ ?_⟩
    have hstep : ∀ n : ℕ, G.loss i (lowerBRIter G (n + 1) |> fun z ↦ deviate (lowerBRIter G n) i
        (z i)) ≤ G.loss i (deviate (lowerBRIter G n) i y) := fun n ↦
      (hbr_inf (lowerBRIter G n) i).2 hy
    have hdev_eq : ∀ n : ℕ,
        deviate (lowerBRIter G n) i (lowerBRIter G (n + 1) i) =
          Function.update (lowerBRIter G n) i (lowerBRIter G (n + 1) i) := fun _ ↦ rfl
    have hlim_lhs : Tendsto (fun n ↦ G.loss i (deviate (lowerBRIter G n) i
        (lowerBRIter G (n + 1) i))) atTop (𝓝 (G.loss i xMin)) := by
      have harg : Tendsto (fun n ↦ deviate (lowerBRIter G n) i (lowerBRIter G (n + 1) i))
          atTop (𝓝 xMin) := by
        rw [tendsto_pi_nhds] at hlt ⊢
        intro j
        by_cases hj : j = i
        · subst hj
          simp only [deviate_same]
          exact (hlt j).comp (tendsto_add_atTop_nat 1)
        · simpa only [deviate_of_ne _ hj] using hlt j
      exact (hloss_cont i).continuousAt.tendsto.comp harg
    have hlim_rhs : Tendsto (fun n ↦ G.loss i (deviate (lowerBRIter G n) i y))
        atTop (𝓝 (G.loss i (deviate xMin i y))) :=
      (hloss_cont i).continuousAt.tendsto.comp ((hcont_dev i y).continuousAt.tendsto.comp hlt)
    exact le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs hstep
  have hxMax_ne : G.IsNashEquilibrium xMax := by
    refine ⟨huniv xMax, fun i y hy ↦ ?_⟩
    have hstep : ∀ n : ℕ, G.loss i (deviate (upperBRIter G n) i (upperBRIter G (n + 1) i)) ≤
        G.loss i (deviate (upperBRIter G n) i y) := fun n ↦
      (hbr_sup (upperBRIter G n) i).2 hy
    have hlim_lhs : Tendsto (fun n ↦ G.loss i (deviate (upperBRIter G n) i
        (upperBRIter G (n + 1) i))) atTop (𝓝 (G.loss i xMax)) := by
      have harg : Tendsto (fun n ↦ deviate (upperBRIter G n) i (upperBRIter G (n + 1) i))
          atTop (𝓝 xMax) := by
        rw [tendsto_pi_nhds] at hut ⊢
        intro j
        by_cases hj : j = i
        · subst hj
          simp only [deviate_same]
          exact (hut j).comp (tendsto_add_atTop_nat 1)
        · simpa only [deviate_of_ne _ hj] using hut j
      exact (hloss_cont i).continuousAt.tendsto.comp harg
    have hlim_rhs : Tendsto (fun n ↦ G.loss i (deviate (upperBRIter G n) i y))
        atTop (𝓝 (G.loss i (deviate xMax i y))) :=
      (hloss_cont i).continuousAt.tendsto.comp ((hcont_dev i y).continuousAt.tendsto.comp hut)
    exact le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs hstep
  refine ⟨hlt, hut, hxMin_ne, hxMax_ne, fun x hx ↦ ?_⟩
  have hb := br_iter_brackets_nash hprof hsub hid hbr_inf hbr_sup hx
  exact ⟨iSup_le fun n ↦ (hb n).1, le_iInf fun n ↦ (hb n).2⟩

/-- Strategy profile `x` survives `n` rounds of **iterated elimination of strictly dominated
strategies** against the shrinking order box `[lowerBRIter G n, upperBRIter G n]`. -/
def SurvivesOrderIESDS (G : Game ι E) : ℕ → (∀ i, E i) → Prop
  | 0, _ => True
  | n + 1, x => SurvivesOrderIESDS G n x ∧
      ∀ i, ∀ z : ∀ j, E j, lowerBRIter G n ≤ z → z ≤ upperBRIter G n →
        ¬ (∀ y ∈ G.strategies i, G.loss i (deviate z i y) < G.loss i (deviate z i (x i))) ∧
        (∀ y : E i,
          (∀ w, lowerBRIter G n ≤ w → w ≤ upperBRIter G n →
            G.loss i (deviate w i y) < G.loss i (deviate w i (x i))) → False)

/-- **Milgrom–Roberts rationalizability bracketing** (`[milgrom1990]`, Theorem 5):
in a game with submodular own losses and strategic complements on arbitrary complete lattices,
any profile `x` whose components lie in `bestResponseSet G i (z_k)` for some profiles `z_k` inside
`[lowerBRIter G k, upperBRIter G k]` at every stage `k < n` is bracketed by
`lowerBRIter G n ≤ x ≤ upperBRIter G n` (hence if `⨆ lowerBRIter = ⨅ upperBRIter`, the unique
pure Nash equilibrium is the unique serially undominated profile!).
This statement differs from `[milgrom1990]` by giving the direct induction bracketing for
arbitrary complete-lattice profile spaces. -/
@[main_result, cite milgrom1990 "Theorem 5, rationalizable strategy bracketing"
  (relation := adapted)]
theorem supermodular_rationalizable_bracketed {G : Game ι E}
    (hprof : ∀ i, G.strategies i = univ)
    (hsub : G.IsSubmodularInOwn) (hid : G.HasIncreasingDifferences)
    (hbr_inf : ∀ x i, sInf (G.bestResponseSet i x) ∈ G.bestResponseSet i x)
    (hbr_sup : ∀ x i, sSup (G.bestResponseSet i x) ∈ G.bestResponseSet i x)
    {x : ∀ i, E i} {n : ℕ}
    (hrat : ∀ k < n, ∀ i, ∃ z : ∀ j, E j,
      lowerBRIter G k ≤ z ∧ z ≤ upperBRIter G k ∧ x i ∈ G.bestResponseSet i z) :
    lowerBRIter G n ≤ x ∧ x ≤ upperBRIter G n := by
  have huniv : ∀ z : ∀ j, E j, z ∈ G.profiles := fun z ↦
    G.mem_profiles.mpr fun j ↦ by rw [hprof j]; exact mem_univ _
  have hsl : ∀ j, IsSublattice (G.strategies j) := fun j ↦ by
    rw [hprof j]; exact isSublattice_univ
  induction n with
  | zero => exact ⟨bot_le, le_top⟩
  | succ k ih =>
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · obtain ⟨z, hlo, _, hxi⟩ := hrat k (Nat.lt_succ_self k) i
      have htop := (topkis_bestResponse_strongSetOrder hsl hsub hid
        (huniv (lowerBRIter G k)) (huniv z) hlo i (hbr_inf (lowerBRIter G k) i) hxi).1
      exact le_trans (sInf_le htop) inf_le_right
    · obtain ⟨z, _, hhi, hxi⟩ := hrat k (Nat.lt_succ_self k) i
      have htop := (topkis_bestResponse_strongSetOrder hsl hsub hid
        (huniv z) (huniv (upperBRIter G k)) hhi i hxi (hbr_sup (upperBRIter G k) i)).2
      exact le_trans le_sup_left (le_sSup htop)

end IteratedBestResponse

section ConditionallyCompleteInterval

variable {ι : Type*} [DecidableEq ι] {E : ι → Type*} [∀ i, ConditionallyCompleteLattice (E i)]

/-- Nonempty closed order interval `Icc a b` in a `ConditionallyCompleteLattice` is a
`CompleteLattice`. -/
@[instance_reducible]
private noncomputable def completeLatticeIcc {α : Type*} [ConditionallyCompleteLattice α]
    {a b : α} (hab : a ≤ b) : CompleteLattice (Icc a b) := by
  classical
  refine
    { sup := fun x y ↦ ⟨x.1 ⊔ y.1, le_trans x.2.1 le_sup_left, sup_le x.2.2 y.2.2⟩
      inf := fun x y ↦ ⟨x.1 ⊓ y.1, le_inf x.2.1 y.2.1, le_trans inf_le_left x.2.2⟩
      le_sup_left := fun _ _ ↦ le_sup_left
      le_sup_right := fun _ _ ↦ le_sup_right
      sup_le := fun _ _ _ h1 h2 ↦ sup_le h1 h2
      inf_le_left := fun _ _ ↦ inf_le_left
      inf_le_right := fun _ _ ↦ inf_le_right
      le_inf := fun _ _ _ h1 h2 ↦ le_inf h1 h2
      top := ⟨b, hab, le_rfl⟩
      bot := ⟨a, le_rfl, hab⟩
      le_top := fun x ↦ x.2.2
      bot_le := fun x ↦ x.2.1
      sSup := fun S ↦
        if hne : S.Nonempty then
          ⟨sSup (Subtype.val '' S),
            le_trans hne.some.2.1 (le_csSup ⟨b, by rintro _ ⟨y, _, rfl⟩; exact y.2.2⟩
              ⟨hne.some, hne.some_mem, rfl⟩),
            csSup_le (hne.image Subtype.val) (by rintro _ ⟨y, _, rfl⟩; exact y.2.2)⟩
        else ⟨a, le_rfl, hab⟩
      sInf := fun S ↦
        if hne : S.Nonempty then
          ⟨sInf (Subtype.val '' S),
            le_csInf (hne.image Subtype.val) (by rintro _ ⟨y, _, rfl⟩; exact y.2.1),
            le_trans (csInf_le ⟨a, by rintro _ ⟨y, _, rfl⟩; exact y.2.1⟩
              ⟨hne.some, hne.some_mem, rfl⟩) hne.some.2.2⟩
        else ⟨b, hab, le_rfl⟩
      isLUB_sSup := fun S ↦ by
        by_cases hne : S.Nonempty
        · simp only [hne, ↓reduceDIte]
          refine ⟨fun x hx ↦ le_csSup ⟨b, by rintro _ ⟨y, _, rfl⟩; exact y.2.2⟩ ⟨x, hx, rfl⟩,
            fun y hy ↦ csSup_le (hne.image Subtype.val) ?_⟩
          rintro _ ⟨x, hx, rfl⟩; exact hy hx
        · simp only [hne, ↓reduceDIte]
          refine ⟨fun x hx ↦ absurd ⟨x, hx⟩ hne, fun y _ ↦ y.2.1⟩
      isGLB_sInf := fun S ↦ by
        by_cases hne : S.Nonempty
        · simp only [hne, ↓reduceDIte]
          refine ⟨fun x hx ↦ csInf_le ⟨a, by rintro _ ⟨y, _, rfl⟩; exact y.2.1⟩ ⟨x, hx, rfl⟩,
            fun y hy ↦ le_csInf (hne.image Subtype.val) ?_⟩
          rintro _ ⟨x, hx, rfl⟩; exact hy hx
        · simp only [hne, ↓reduceDIte]
          refine ⟨fun x hx ↦ absurd ⟨x, hx⟩ hne, fun y _ ↦ y.2.2⟩ }

/-- **Tarski extremal Nash equilibria on incomplete (conditionally complete) lattices**
(`[topkis1998]`): for any game whose strategy spaces are nonempty closed order intervals
`Icc (a i) (b i)` inside arbitrary `ConditionallyCompleteLattice` spaces `E i` (such as `ℝ` or
ordered Banach lattices `L^p`, without requiring global `⊥`/`⊤` on `E i`), own-strategy
submodularity, strategic complements, and attained `sInf`/`sSup` best responses yield least and
greatest pure Nash equilibria `xMin ≤ xMax` in `∀ i, Icc (a i) (b i)` bracketing every pure Nash
equilibrium.
This statement differs from `[topkis1998]` by lifting Knaster–Tarski equilibrium existence to
arbitrary conditionally complete lattices restricted to closed order intervals. -/
@[main_result, cite topkis1998 "Theorem 4.2.1, supermodular game equilibria on order intervals"
  (relation := adapted)]
theorem exists_least_greatest_nash_order_interval (G : Game ι E) {a b : ∀ i, E i}
    (hab : ∀ i, a i ≤ b i)
    (hstrat : ∀ i, G.strategies i = Icc (a i) (b i))
    (hsub : G.IsSubmodularInOwn) (hid : G.HasIncreasingDifferences)
    (hbr_inf : ∀ x ∈ G.profiles, ∀ i, sInf (G.bestResponseSet i x) ∈ G.bestResponseSet i x)
    (hbr_sup : ∀ x ∈ G.profiles, ∀ i, sSup (G.bestResponseSet i x) ∈ G.bestResponseSet i x) :
    ∃ xMin xMax : ∀ i, E i,
      G.IsNashEquilibrium xMin ∧ G.IsNashEquilibrium xMax ∧ xMin ≤ xMax ∧
        ∀ x, G.IsNashEquilibrium x → xMin ≤ x ∧ x ≤ xMax := by
  let _ : ∀ i, CompleteLattice (Icc (a i) (b i)) := fun i ↦ completeLatticeIcc (hab i)
  let G' : Game ι (fun i ↦ Icc (a i) (b i)) := {
    strategies := fun _ ↦ univ
    loss := fun i x ↦ G.loss i (fun j ↦ (x j).1) }
  have hval_prof : ∀ x : ∀ i, Icc (a i) (b i), (fun j ↦ (x j).1) ∈ G.profiles := fun x ↦
    G.mem_profiles.mpr fun j ↦ by rw [hstrat j]; exact (x j).2
  have hdev : ∀ (p : ∀ j, Icc (a j) (b j)) (i : ι) (w : Icc (a i) (b i)),
      (fun j ↦ (deviate p i w j).1) = deviate (fun j ↦ (p j).1) i w.1 := fun p i w ↦ by
    funext j; by_cases hj : j = i
    · subst hj; simp [deviate_same]
    · simp [deviate_of_ne _ hj]
  have hsub' : G'.IsSubmodularInOwn := fun x _ i y _ z _ ↦ by
    have h1 : (y ⊓ z).1 = y.1 ⊓ z.1 := rfl
    have h2 : (y ⊔ z).1 = y.1 ⊔ z.1 := rfl
    simpa only [G', hdev, h1, h2] using hsub (hval_prof x) i
      (by rw [hstrat i]; exact y.2) (by rw [hstrat i]; exact z.2)
  have hid' : G'.HasIncreasingDifferences := fun x x' _ _ hxx' i y z _ _ hyz ↦ by
    simpa only [G', hdev] using hid (hval_prof x) (hval_prof x') (fun j ↦ hxx' j) i
      (by rw [hstrat i]; exact y.2) (by rw [hstrat i]; exact z.2) hyz
  have hbr_eq : ∀ (x : ∀ j, Icc (a j) (b j)) i (y : Icc (a i) (b i)),
      y ∈ G'.bestResponseSet i x ↔ y.1 ∈ G.bestResponseSet i (fun j ↦ (x j).1) := by
    intro x i y
    constructor
    · intro hy
      refine ⟨by rw [hstrat i]; exact y.2, fun w hw ↦ ?_⟩
      rw [hstrat i] at hw
      have := hy.2 (mem_univ (⟨w, hw⟩ : Icc (a i) (b i)))
      change G.loss i (fun j ↦ (deviate x i y j).1) ≤
        G.loss i (fun j ↦ (deviate x i ⟨w, hw⟩ j).1) at this
      rw [hdev, hdev] at this; exact this
    · intro hy
      refine ⟨mem_univ y, fun w _ ↦ ?_⟩
      have := hy.2 (by rw [hstrat i]; exact w.2)
      change G.loss i (fun j ↦ (deviate x i y j).1) ≤
        G.loss i (fun j ↦ (deviate x i w j).1)
      rw [hdev, hdev]; exact this
  have hbr_inf' : ∀ x i, sInf (G'.bestResponseSet i x) ∈ G'.bestResponseSet i x := by
    classical
    intro x i
    have hm := hbr_inf (fun j ↦ (x j).1) (hval_prof x) i
    have hne : (G'.bestResponseSet i x).Nonempty := by
      have hmem : sInf (G.bestResponseSet i (fun j ↦ (x j).1)) ∈ Icc (a i) (b i) := by
        rw [← hstrat i]; exact hm.1
      exact ⟨⟨_, hmem⟩, (hbr_eq x i _).mpr hm⟩
    have hval_eq : (sInf (G'.bestResponseSet i x)).1 =
        sInf (G.bestResponseSet i (fun j ↦ (x j).1)) := by
      change (if h : (G'.bestResponseSet i x).Nonempty then
        (⟨sInf (Subtype.val '' G'.bestResponseSet i x), _⟩ : Icc (a i) (b i)) else _).1 = _
      simp only [hne, ↓reduceDIte]
      apply congrArg sInf
      ext w
      constructor
      · rintro ⟨y, hy, rfl⟩; exact (hbr_eq x i y).mp hy
      · intro hw
        have hw_mem : w ∈ Icc (a i) (b i) := by rw [← hstrat i]; exact hw.1
        exact ⟨⟨w, hw_mem⟩, (hbr_eq x i ⟨w, hw_mem⟩).mpr hw, rfl⟩
    exact (hbr_eq x i _).mpr (hval_eq ▸ hm)
  have hbr_sup' : ∀ x i, sSup (G'.bestResponseSet i x) ∈ G'.bestResponseSet i x := by
    classical
    intro x i
    have hm := hbr_sup (fun j ↦ (x j).1) (hval_prof x) i
    have hne : (G'.bestResponseSet i x).Nonempty := by
      have hmem : sSup (G.bestResponseSet i (fun j ↦ (x j).1)) ∈ Icc (a i) (b i) := by
        rw [← hstrat i]; exact hm.1
      exact ⟨⟨_, hmem⟩, (hbr_eq x i _).mpr hm⟩
    have hval_eq : (sSup (G'.bestResponseSet i x)).1 =
        sSup (G.bestResponseSet i (fun j ↦ (x j).1)) := by
      change (if h : (G'.bestResponseSet i x).Nonempty then
        (⟨sSup (Subtype.val '' G'.bestResponseSet i x), _⟩ : Icc (a i) (b i)) else _).1 = _
      simp only [hne, ↓reduceDIte]
      apply congrArg sSup
      ext w
      constructor
      · rintro ⟨y, hy, rfl⟩; exact (hbr_eq x i y).mp hy
      · intro hw
        have hw_mem : w ∈ Icc (a i) (b i) := by rw [← hstrat i]; exact hw.1
        exact ⟨⟨w, hw_mem⟩, (hbr_eq x i ⟨w, hw_mem⟩).mpr hw, rfl⟩
    exact (hbr_eq x i _).mpr (hval_eq ▸ hm)
  obtain ⟨xMin', xMax', hmin_ne, hmax_ne, hle, hbrack⟩ :=
    G'.exists_least_greatest_isNashEquilibrium (fun _ ↦ rfl) hsub' hid' hbr_inf' hbr_sup'
  have hne_iff : ∀ x : ∀ j, Icc (a j) (b j),
      G'.IsNashEquilibrium x ↔ G.IsNashEquilibrium (fun j ↦ (x j).1) := fun x ↦ by
    constructor
    · intro h
      refine ⟨hval_prof x, fun i w hw ↦ ?_⟩
      rw [hstrat i] at hw
      have := h.2 i ⟨w, hw⟩ (mem_univ _)
      change G.loss i (fun j ↦ (x j).1) ≤ G.loss i (fun j ↦ (deviate x i ⟨w, hw⟩ j).1) at this
      simpa only [hdev] using this
    · intro h
      refine ⟨G'.mem_profiles.mpr fun _ ↦ mem_univ _, fun i w _ ↦ ?_⟩
      change G.loss i (fun j ↦ (x j).1) ≤ G.loss i (fun j ↦ (deviate x i w j).1)
      simpa only [hdev] using h.2 i w.1 (by rw [hstrat i]; exact w.2)
  refine ⟨fun j ↦ (xMin' j).1, fun j ↦ (xMax' j).1,
    (hne_iff xMin').mp hmin_ne, (hne_iff xMax').mp hmax_ne, fun j ↦ hle j, ?_⟩
  intro x hx
  have hx_mem : ∀ j, x j ∈ Icc (a j) (b j) := fun j ↦ by
    rw [← hstrat j]; exact (G.mem_profiles.mp hx.1) j
  have hsub_ne : G'.IsNashEquilibrium (fun j ↦ ⟨x j, hx_mem j⟩) :=
    (hne_iff (fun j ↦ ⟨x j, hx_mem j⟩)).mpr hx
  obtain ⟨h1, h2⟩ := hbrack _ hsub_ne
  exact ⟨fun j ↦ h1 j, fun j ↦ h2 j⟩

/-- **Order-interval monotone comparative statics** (`[topkis1998]`, Theorem 4.2.2):
for a parameterized family `G : Θ → Game ι E` over any preorder `Θ` on closed order intervals
`Icc (a i) (b i)` in arbitrary `ConditionallyCompleteLattice` spaces `E i`, if raising
`θ₁ ≤ θ₂` weakly decreases the marginal loss of raising `y ≤ z`, then extremal Nash equilibria
shift monotonically upward (`xMin θ₁ ≤ xMin θ₂` and `xMax θ₁ ≤ xMax θ₂`).
This statement differs from `[topkis1998]` by lifting extremal equilibrium comparative statics to
arbitrary conditionally complete lattices on closed order intervals. -/
@[main_result, cite topkis1998 "Theorem 4.2.2, monotone comparative statics on order intervals"
  (relation := adapted)]
theorem interval_comparative_statics_least_greatest {Θ : Type*} [Preorder Θ]
    (G : Θ → Game ι E) {a b : ∀ i, E i} (hab : ∀ i, a i ≤ b i)
    (hstrat : ∀ θ i, (G θ).strategies i = Icc (a i) (b i))
    (hsub : ∀ θ, (G θ).IsSubmodularInOwn) (hid : ∀ θ, (G θ).HasIncreasingDifferences)
    (hbr_inf : ∀ θ, ∀ x ∈ (G θ).profiles, ∀ i,
      sInf ((G θ).bestResponseSet i x) ∈ (G θ).bestResponseSet i x)
    (hbr_sup : ∀ θ, ∀ x ∈ (G θ).profiles, ∀ i,
      sSup ((G θ).bestResponseSet i x) ∈ (G θ).bestResponseSet i x)
    (hparam : ∀ ⦃θ₁ θ₂ : Θ⦄, θ₁ ≤ θ₂ →
      ∀ x ∈ (G θ₁).profiles, ∀ i, ∀ ⦃y z : E i⦄,
        y ∈ (G θ₁).strategies i → z ∈ (G θ₁).strategies i → y ≤ z →
        (G θ₂).loss i (deviate x i z) - (G θ₂).loss i (deviate x i y) ≤
          (G θ₁).loss i (deviate x i z) - (G θ₁).loss i (deviate x i y))
    {θ₁ θ₂ : Θ} (hθ : θ₁ ≤ θ₂)
    {xMin₁ xMax₁ xMin₂ xMax₂ : ∀ i, E i}
    (hne₁ : (G θ₁).IsNashEquilibrium xMin₁ ∧ (G θ₁).IsNashEquilibrium xMax₁)
    (hbr₁ : ∀ x, (G θ₁).IsNashEquilibrium x → xMin₁ ≤ x ∧ x ≤ xMax₁)
    (hne₂ : (G θ₂).IsNashEquilibrium xMin₂ ∧ (G θ₂).IsNashEquilibrium xMax₂)
    (hbr₂ : ∀ x, (G θ₂).IsNashEquilibrium x → xMin₂ ≤ x ∧ x ≤ xMax₂) :
    xMin₁ ≤ xMin₂ ∧ xMax₁ ≤ xMax₂ := by
  let _ : ∀ i, CompleteLattice (Icc (a i) (b i)) := fun i ↦ completeLatticeIcc (hab i)
  have hbr_inf_mono : ∀ x ∈ (G θ₁).profiles, ∀ i,
      sInf ((G θ₁).bestResponseSet i x) ≤ sInf ((G θ₂).bestResponseSet i x) := by
    intro x hx i
    have hx₂ : x ∈ (G θ₂).profiles := (G θ₂).mem_profiles.mpr fun j ↦ by
      rw [hstrat θ₂ j, ← hstrat θ₁ j]; exact ((G θ₁).mem_profiles.mp hx) j
    set p₁ := sInf ((G θ₁).bestResponseSet i x)
    set p₂ := sInf ((G θ₂).bestResponseSet i x)
    have hp₁ := hbr_inf θ₁ x hx i
    have hp₂ := hbr_inf θ₂ x hx₂ i
    have hp₁_mem : p₁ ∈ Icc (a i) (b i) := by rw [← hstrat θ₁ i]; exact hp₁.1
    have hp₂_mem : p₂ ∈ Icc (a i) (b i) := by rw [← hstrat θ₂ i]; exact hp₂.1
    have hinf_mem : p₁ ⊓ p₂ ∈ (G θ₁).strategies i := by
      rw [hstrat θ₁ i]; exact ⟨le_inf hp₁_mem.1 hp₂_mem.1, le_trans inf_le_left hp₁_mem.2⟩
    have hsup_mem : p₁ ⊔ p₂ ∈ (G θ₂).strategies i := by
      rw [hstrat θ₂ i]; exact ⟨le_trans hp₁_mem.1 le_sup_left, sup_le hp₁_mem.2 hp₂_mem.2⟩
    have hm1 : (G θ₁).loss i (deviate x i p₁) ≤ (G θ₁).loss i (deviate x i (p₁ ⊓ p₂)) :=
      hp₁.2 hinf_mem
    have hm2 : (G θ₂).loss i (deviate x i p₂) ≤ (G θ₂).loss i (deviate x i (p₁ ⊔ p₂)) :=
      hp₂.2 hsup_mem
    have hsub1 := hsub θ₁ hx i hp₁.1 (by rw [hstrat θ₁ i]; exact hp₂_mem)
    have hpar := hparam hθ x hx i (by rw [hstrat θ₁ i]; exact hp₂_mem)
      (by rw [hstrat θ₁ i]; exact ⟨le_trans hp₁_mem.1 le_sup_left, sup_le hp₁_mem.2 hp₂_mem.2⟩)
      le_sup_right
    have heq : (G θ₁).loss i (deviate x i (p₁ ⊓ p₂)) = (G θ₁).loss i (deviate x i p₁) := by
      linarith
    have hmem_inf : p₁ ⊓ p₂ ∈ (G θ₁).bestResponseSet i x :=
      ⟨hinf_mem, fun z hz ↦ by
        change (G θ₁).loss i (deviate x i (p₁ ⊓ p₂)) ≤ _
        rw [heq]; exact hp₁.2 hz⟩
    exact le_trans (csInf_le ⟨a i, fun z hz ↦ by
        have := hz.1; rw [hstrat θ₁ i] at this; exact this.1⟩ hmem_inf) inf_le_right
  have hbr_sup_mono : ∀ x ∈ (G θ₁).profiles, ∀ i,
      sSup ((G θ₁).bestResponseSet i x) ≤ sSup ((G θ₂).bestResponseSet i x) := by
    intro x hx i
    have hx₂ : x ∈ (G θ₂).profiles := (G θ₂).mem_profiles.mpr fun j ↦ by
      rw [hstrat θ₂ j, ← hstrat θ₁ j]; exact ((G θ₁).mem_profiles.mp hx) j
    set p₁ := sSup ((G θ₁).bestResponseSet i x)
    set p₂ := sSup ((G θ₂).bestResponseSet i x)
    have hp₁ := hbr_sup θ₁ x hx i
    have hp₂ := hbr_sup θ₂ x hx₂ i
    have hp₁_mem : p₁ ∈ Icc (a i) (b i) := by rw [← hstrat θ₁ i]; exact hp₁.1
    have hp₂_mem : p₂ ∈ Icc (a i) (b i) := by rw [← hstrat θ₂ i]; exact hp₂.1
    have hinf_mem : p₁ ⊓ p₂ ∈ (G θ₁).strategies i := by
      rw [hstrat θ₁ i]; exact ⟨le_inf hp₁_mem.1 hp₂_mem.1, le_trans inf_le_left hp₁_mem.2⟩
    have hsup_mem : p₁ ⊔ p₂ ∈ (G θ₂).strategies i := by
      rw [hstrat θ₂ i]; exact ⟨le_trans hp₁_mem.1 le_sup_left, sup_le hp₁_mem.2 hp₂_mem.2⟩
    have hm1 : (G θ₁).loss i (deviate x i p₁) ≤ (G θ₁).loss i (deviate x i (p₁ ⊓ p₂)) :=
      hp₁.2 hinf_mem
    have hm2 : (G θ₂).loss i (deviate x i p₂) ≤ (G θ₂).loss i (deviate x i (p₁ ⊔ p₂)) :=
      hp₂.2 hsup_mem
    have hsub1 := hsub θ₁ hx i hp₁.1 (by rw [hstrat θ₁ i]; exact hp₂_mem)
    have hpar := hparam hθ x hx i (by rw [hstrat θ₁ i]; exact hp₂_mem)
      (by rw [hstrat θ₁ i]; exact ⟨le_trans hp₁_mem.1 le_sup_left, sup_le hp₁_mem.2 hp₂_mem.2⟩)
      le_sup_right
    have heq : (G θ₂).loss i (deviate x i (p₁ ⊔ p₂)) = (G θ₂).loss i (deviate x i p₂) := by
      linarith
    have hmem_sup : p₁ ⊔ p₂ ∈ (G θ₂).bestResponseSet i x :=
      ⟨hsup_mem, fun z hz ↦ by
        change (G θ₂).loss i (deviate x i (p₁ ⊔ p₂)) ≤ _
        rw [heq]; exact hp₂.2 hz⟩
    exact le_trans le_sup_left (le_csSup ⟨b i, fun z hz ↦ by
        have := hz.1; rw [hstrat θ₂ i] at this; exact this.2⟩ hmem_sup)
  -- `xMin₂` is a pre-fixed point of `brInfOp (G θ₁)`, hence `xMin₁ ≤ xMin₂`.
  have hxMin₂_prof₁ : xMin₂ ∈ (G θ₁).profiles := (G θ₁).mem_profiles.mpr fun j ↦ by
    rw [hstrat θ₁ j, ← hstrat θ₂ j]; exact ((G θ₂).mem_profiles.mp hne₂.1.1) j
  have hpre_inf : ∀ i, sInf ((G θ₁).bestResponseSet i xMin₂) ≤ xMin₂ i := fun i ↦ by
    have h1 := hbr_inf_mono xMin₂ hxMin₂_prof₁ i
    have h2 : xMin₂ i ∈ (G θ₂).bestResponseSet i xMin₂ :=
      ⟨((G θ₂).mem_profiles.mp hne₂.1.1) i, fun y hy ↦ by
        change (G θ₂).loss i (deviate xMin₂ i (xMin₂ i)) ≤ _
        rw [deviate_self]; exact hne₂.1.2 i y hy⟩
    exact h1.trans (csInf_le ⟨a i, fun z hz ↦ by
      have := hz.1; rw [hstrat θ₂ i] at this; exact this.1⟩ h2)
  have hpost_sup : ∀ i, xMax₁ i ≤ sSup ((G θ₂).bestResponseSet i xMax₁) := fun i ↦ by
    have h1 := hbr_sup_mono xMax₁ hne₁.2.1 i
    have h2 : xMax₁ i ∈ (G θ₁).bestResponseSet i xMax₁ :=
      ⟨((G θ₁).mem_profiles.mp hne₁.2.1) i, fun y hy ↦ by
        change (G θ₁).loss i (deviate xMax₁ i (xMax₁ i)) ≤ _
        rw [deviate_self]; exact hne₁.2.2 i y hy⟩
    exact (le_csSup ⟨b i, fun z hz ↦ by
      have := hz.1; rw [hstrat θ₁ i] at this; exact this.2⟩ h2).trans h1
  -- Apply Knaster–Tarski directly to the subtype operators of `G θ₁` and `G θ₂`.
  have hmin_le : xMin₁ ≤ xMin₂ := by
    let T₁ : (∀ i, Icc (a i) (b i)) →o (∀ i, Icc (a i) (b i)) := {
      toFun := fun x i ↦
        have hm := hbr_inf θ₁ (fun j ↦ (x j).1)
          ((G θ₁).mem_profiles.mpr fun j ↦ by rw [hstrat θ₁ j]; exact (x j).2) i
        ⟨sInf ((G θ₁).bestResponseSet i (fun j ↦ (x j).1)), by
          rw [← hstrat θ₁ i]; exact hm.1⟩
      monotone' := fun x x' hxx' i ↦ by
        have hpx : (fun j ↦ (x j).1) ∈ (G θ₁).profiles :=
          (G θ₁).mem_profiles.mpr fun j ↦ by rw [hstrat θ₁ j]; exact (x j).2
        have hpx' : (fun j ↦ (x' j).1) ∈ (G θ₁).profiles :=
          (G θ₁).mem_profiles.mpr fun j ↦ by rw [hstrat θ₁ j]; exact (x' j).2
        have hsl : ∀ j, IsSublattice ((G θ₁).strategies j) := fun j ↦ by
          rw [hstrat θ₁ j]; intro u hu v hv
          exact ⟨⟨le_inf hu.1 hv.1, le_trans inf_le_left hu.2⟩,
            ⟨le_trans hu.1 le_sup_left, sup_le hu.2 hv.2⟩⟩
        have htop := (topkis_bestResponse_strongSetOrder hsl (hsub θ₁) (hid θ₁)
          hpx hpx' (fun j ↦ hxx' j) i (hbr_inf θ₁ _ hpx i) (hbr_inf θ₁ _ hpx' i)).1
        change sInf ((G θ₁).bestResponseSet i (fun j ↦ (x j).1)) ≤
          sInf ((G θ₁).bestResponseSet i (fun j ↦ (x' j).1))
        exact le_trans (csInf_le ⟨a i, fun z hz ↦ by
          have := hz.1; rw [hstrat θ₁ i] at this; exact this.1⟩ htop) inf_le_right }
    let xMin₂' : ∀ i, Icc (a i) (b i) := fun i ↦
      ⟨xMin₂ i, by rw [← hstrat θ₂ i]; exact ((G θ₂).mem_profiles.mp hne₂.1.1) i⟩
    have hlfp_le : OrderHom.lfp T₁ ≤ xMin₂' := OrderHom.lfp_le T₁ (fun i ↦ hpre_inf i)
    have hlfp_ne : (G θ₁).IsNashEquilibrium (fun j ↦ (OrderHom.lfp T₁ j).1) := by
      refine ⟨(G θ₁).mem_profiles.mpr fun j ↦ by rw [hstrat θ₁ j]; exact (OrderHom.lfp T₁ j).2,
        fun i y hy ↦ ?_⟩
      have hfix : (OrderHom.lfp T₁ i).1 =
          sInf ((G θ₁).bestResponseSet i (fun j ↦ (OrderHom.lfp T₁ j).1)) :=
        congrArg Subtype.val (congrFun (OrderHom.isFixedPt_lfp T₁) i).symm
      have hm := (hbr_inf θ₁ (fun j ↦ (OrderHom.lfp T₁ j).1)
        ((G θ₁).mem_profiles.mpr fun j ↦ by rw [hstrat θ₁ j]; exact (OrderHom.lfp T₁ j).2) i).2 hy
      change (G θ₁).loss i (deviate _ i (sInf _)) ≤ _ at hm
      rwa [← hfix, deviate_self] at hm
    exact (hbr₁ _ hlfp_ne).1.trans (fun i ↦ hlfp_le i)
  have hmax_le : xMax₁ ≤ xMax₂ := by
    let S₂ : (∀ i, Icc (a i) (b i)) →o (∀ i, Icc (a i) (b i)) := {
      toFun := fun x i ↦
        have hm := hbr_sup θ₂ (fun j ↦ (x j).1)
          ((G θ₂).mem_profiles.mpr fun j ↦ by rw [hstrat θ₂ j]; exact (x j).2) i
        ⟨sSup ((G θ₂).bestResponseSet i (fun j ↦ (x j).1)), by
          rw [← hstrat θ₂ i]; exact hm.1⟩
      monotone' := fun x x' hxx' i ↦ by
        have hpx : (fun j ↦ (x j).1) ∈ (G θ₂).profiles :=
          (G θ₂).mem_profiles.mpr fun j ↦ by rw [hstrat θ₂ j]; exact (x j).2
        have hpx' : (fun j ↦ (x' j).1) ∈ (G θ₂).profiles :=
          (G θ₂).mem_profiles.mpr fun j ↦ by rw [hstrat θ₂ j]; exact (x' j).2
        have hsl : ∀ j, IsSublattice ((G θ₂).strategies j) := fun j ↦ by
          rw [hstrat θ₂ j]; intro u hu v hv
          exact ⟨⟨le_inf hu.1 hv.1, le_trans inf_le_left hu.2⟩,
            ⟨le_trans hu.1 le_sup_left, sup_le hu.2 hv.2⟩⟩
        have htop := (topkis_bestResponse_strongSetOrder hsl (hsub θ₂) (hid θ₂)
          hpx hpx' (fun j ↦ hxx' j) i (hbr_sup θ₂ _ hpx i) (hbr_sup θ₂ _ hpx' i)).2
        change sSup ((G θ₂).bestResponseSet i (fun j ↦ (x j).1)) ≤
          sSup ((G θ₂).bestResponseSet i (fun j ↦ (x' j).1))
        exact le_trans le_sup_left (le_csSup ⟨b i, fun z hz ↦ by
          have := hz.1; rw [hstrat θ₂ i] at this; exact this.2⟩ htop) }
    let xMax₁' : ∀ i, Icc (a i) (b i) := fun i ↦
      ⟨xMax₁ i, by rw [← hstrat θ₁ i]; exact ((G θ₁).mem_profiles.mp hne₁.2.1) i⟩
    have hle_gfp : xMax₁' ≤ OrderHom.gfp S₂ := OrderHom.le_gfp S₂ (fun i ↦ hpost_sup i)
    have hgfp_ne : (G θ₂).IsNashEquilibrium (fun j ↦ (OrderHom.gfp S₂ j).1) := by
      refine ⟨(G θ₂).mem_profiles.mpr fun j ↦ by rw [hstrat θ₂ j]; exact (OrderHom.gfp S₂ j).2,
        fun i y hy ↦ ?_⟩
      have hfix : (OrderHom.gfp S₂ i).1 =
          sSup ((G θ₂).bestResponseSet i (fun j ↦ (OrderHom.gfp S₂ j).1)) :=
        congrArg Subtype.val (congrFun (OrderHom.isFixedPt_gfp S₂) i).symm
      have hm := (hbr_sup θ₂ (fun j ↦ (OrderHom.gfp S₂ j).1)
        ((G θ₂).mem_profiles.mpr fun j ↦ by rw [hstrat θ₂ j]; exact (OrderHom.gfp S₂ j).2) i).2 hy
      change (G θ₂).loss i (deviate _ i (sSup _)) ≤ _ at hm
      rwa [← hfix, deviate_self] at hm
    exact le_trans (fun i ↦ hle_gfp i) (hbr₂ _ hgfp_ne).2
  exact ⟨hmin_le, hmax_le⟩

end ConditionallyCompleteInterval

end OptimizationDynamics.Game
