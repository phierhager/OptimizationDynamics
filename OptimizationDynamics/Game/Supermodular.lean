/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Equilibrium
import OptimizationDynamics.Meta.Provenance

/-!
# Supermodular games, strategic complements, and Tarski extremal equilibria (`10.17`–`10.18`)

We formalize Topkis's theory of supermodular games and strategic complements/substitutes in the
library's loss-minimization convention:

1. **Submodular own losses & Strategic Complements / Substitutes (`10.18`)**:
   - `IsSublattice` and `IsSubmodularInOwn`: submodularity of `z ↦ G.loss i (deviate x i z)` on
     lattice strategy sets (automatic for any linear order, `isSubmodularInOwn_of_linearOrder`).
   - `HasIncreasingDifferences`: strategic complements (marginal loss of raising `a` to `b`
     decreases when opponents raise `x` to `x'`, i.e., `u = -loss` has increasing differences).
   - `HasDecreasingDifferences`: strategic substitutes.
2. **Topkis's Strong-Set-Order Monotonicity (`topkis_bestResponse_strongSetOrder`)**:
   if `x ≤ x'`, `a ∈ bestResponse G i x`, and `b ∈ bestResponse G i x'`, then
   `a ⊓ b ∈ bestResponse G i x` and `a ⊔ b ∈ bestResponse G i x'`.
3. **Tarski Existence & Extremal Nash Equilibria (`10.17`)**:
   when `E i` are complete lattices and each best-response set is nonempty with attained `sInf`
   and `sSup` (in particular for finite chains/lattices or continuous losses on compact
   intervals), the least and greatest best-response selections are monotone maps whose
   Knaster–Tarski fixed points `x_min ≤ x_max` are the **least and greatest pure Nash equilibria**,
   bracketing *every* Nash equilibrium (`x_min ≤ x ≤ x_max`).
4. **Two-Player Strategic Substitutes & Monotone Comparative Statics (`10.17`–`10.18`)**:
   - `twoPlayer_strategicSubstitutes_orderDual`: order-dualizing the second player turns a
     two-player strategic-substitutes game into one of strategic complements.
   - `comparativeStatics_least_greatest`: when losses also have increasing differences with an
     external parameter `θ`, both `x_min θ` and `x_max θ` are monotone nondecreasing in `θ`.
-/

@[expose] public section

namespace OptimizationDynamics.Game

section LatticeDefinitions

variable {ι : Type*} {E : ι → Type*}

/-- Subset `s` of a lattice is a *sublattice* if it is closed under `⊓` and `⊔`. -/
def IsSublattice {α : Type*} [Lattice α] (s : Set α) : Prop :=
  ∀ ⦃a⦄, a ∈ s → ∀ ⦃b⦄, b ∈ s → a ⊓ b ∈ s ∧ a ⊔ b ∈ s

theorem isSublattice_univ {α : Type*} [Lattice α] : IsSublattice (Set.univ : Set α) :=
  fun _ _ _ _ ↦ ⟨Set.mem_univ _, Set.mem_univ _⟩

theorem isSublattice_of_linearOrder {α : Type*} [LinearOrder α] (s : Set α) : IsSublattice s := by
  intro a ha b hb
  rcases le_total a b with hab | hba
  · simpa [inf_of_le_left hab, sup_of_le_right hab] using ⟨ha, hb⟩
  · simpa [inf_of_le_right hba, sup_of_le_left hba] using ⟨hb, ha⟩

/-- Player `i`'s best-response set at profile `x`. -/
def bestResponseSet (G : Game ι E) [DecidableEq ι] (i : ι) (x : ∀ j, E j) : Set (E i) :=
  {y ∈ G.strategies i | IsMinOn (fun z ↦ G.loss i (deviate x i z)) (G.strategies i) y}

variable [DecidableEq ι] [∀ i, Lattice (E i)]

/-- Own-strategy *submodularity of losses* (equivalently supermodularity of utilities):
for every profile `x ∈ G.profiles`, player `i`, and strategies `a, b ∈ G.strategies i`,
`loss i (x_{-i}, a ⊓ b) + loss i (x_{-i}, a ⊔ b) ≤ loss i (x_{-i}, a) + loss i (x_{-i}, b)`. -/
def IsSubmodularInOwn (G : Game ι E) : Prop :=
  ∀ ⦃x⦄, x ∈ G.profiles → ∀ i, ∀ ⦃a⦄, a ∈ G.strategies i → ∀ ⦃b⦄, b ∈ G.strategies i →
    G.loss i (deviate x i (a ⊓ b)) + G.loss i (deviate x i (a ⊔ b)) ≤
      G.loss i (deviate x i a) + G.loss i (deviate x i b)

/-- Every game on linearly ordered strategy spaces automatically has own-strategy submodular losses
(and supermodular utilities). -/
theorem isSubmodularInOwn_of_linearOrder {ι : Type*} [DecidableEq ι] {E : ι → Type*}
    [∀ i, LinearOrder (E i)] (G : Game ι E) : G.IsSubmodularInOwn := by
  intro x _ i a _ b _
  rcases le_total a b with hab | hba
  · rw [inf_of_le_left hab, sup_of_le_right hab]
  · rw [inf_of_le_right hba, sup_of_le_left hba, add_comm]

/-- **Strategic complements (`10.18`, Topkis increasing differences in utilities).**
In the loss-minimization convention, raising opponents' strategies from `x` to `x'` (`x ≤ x'`)
weakly decreases the marginal loss `loss i (x'_{-i}, b) - loss i (x'_{-i}, a)` of moving from a
lower strategy `a ≤ b` to `b`. -/
def HasIncreasingDifferences (G : Game ι E) : Prop :=
  ∀ ⦃x x' : ∀ j, E j⦄, x ∈ G.profiles → x' ∈ G.profiles → (∀ j, x j ≤ x' j) →
    ∀ i, ∀ ⦃a b : E i⦄, a ∈ G.strategies i → b ∈ G.strategies i → a ≤ b →
      G.loss i (deviate x' i b) - G.loss i (deviate x' i a) ≤
        G.loss i (deviate x i b) - G.loss i (deviate x i a)

/-- **Strategic substitutes (`10.18`, decreasing differences in utilities).**
Raising opponents' strategies from `x` to `x'` (`x ≤ x'`) weakly *increases* the marginal loss of
moving from `a` to `b` (`a ≤ b`). -/
def HasDecreasingDifferences (G : Game ι E) : Prop :=
  ∀ ⦃x x' : ∀ j, E j⦄, x ∈ G.profiles → x' ∈ G.profiles → (∀ j, x j ≤ x' j) →
    ∀ i, ∀ ⦃a b : E i⦄, a ∈ G.strategies i → b ∈ G.strategies i → a ≤ b →
      G.loss i (deviate x i b) - G.loss i (deviate x i a) ≤
        G.loss i (deviate x' i b) - G.loss i (deviate x' i a)

/-- Best-response sets are sublattices under own-strategy submodularity. -/
theorem bestResponseSet_isSublattice {G : Game ι E} (hlat : ∀ i, IsSublattice (G.strategies i))
    (hsub : G.IsSubmodularInOwn) {x : ∀ j, E j} (hx : x ∈ G.profiles) (i : ι) :
    IsSublattice (G.bestResponseSet i x) := by
  intro a ha b hb
  obtain ⟨hinf_s, hsup_s⟩ := hlat i ha.1 hb.1
  have hle_a : G.loss i (deviate x i a) ≤ G.loss i (deviate x i (a ⊓ b)) := ha.2 hinf_s
  have hle_b : G.loss i (deviate x i b) ≤ G.loss i (deviate x i (a ⊔ b)) := hb.2 hsup_s
  have hmod := hsub hx i ha.1 hb.1
  refine ⟨⟨hinf_s, fun z hz ↦ ?_⟩, ⟨hsup_s, fun z hz ↦ ?_⟩⟩
  · have h_eq : G.loss i (deviate x i (a ⊓ b)) = G.loss i (deviate x i a) := by linarith
    change G.loss i (deviate x i (a ⊓ b)) ≤ G.loss i (deviate x i z)
    rw [h_eq]
    exact ha.2 hz
  · have h_eq : G.loss i (deviate x i (a ⊔ b)) = G.loss i (deviate x i b) := by linarith
    change G.loss i (deviate x i (a ⊔ b)) ≤ G.loss i (deviate x i z)
    rw [h_eq]
    exact hb.2 hz

/-- **Topkis's strong-set-order monotonicity theorem (`10.17`, `10.18`).**
In a game with sublattice strategy sets, own-strategy submodular losses, and strategic complements
(`HasIncreasingDifferences`), whenever `x ≤ x'`, `a ∈ bestResponseSet G i x`, and
`b ∈ bestResponseSet G i x'`, we have `a ⊓ b ∈ bestResponseSet G i x` and
`a ⊔ b ∈ bestResponseSet G i x'`. -/
@[main_result, folklore]
theorem topkis_bestResponse_strongSetOrder {G : Game ι E}
    (hlat : ∀ i, IsSublattice (G.strategies i))
    (hsub : G.IsSubmodularInOwn) (hid : G.HasIncreasingDifferences)
    {x x' : ∀ j, E j} (hx : x ∈ G.profiles) (hx' : x' ∈ G.profiles) (hxx' : x ≤ x')
    (i : ι) {a b : E i} (ha : a ∈ G.bestResponseSet i x) (hb : b ∈ G.bestResponseSet i x') :
    a ⊓ b ∈ G.bestResponseSet i x ∧ a ⊔ b ∈ G.bestResponseSet i x' := by
  obtain ⟨hinf_s, hsup_s⟩ := hlat i ha.1 hb.1
  have ha_le : G.loss i (deviate x i a) ≤ G.loss i (deviate x i (a ⊓ b)) := ha.2 hinf_s
  have hb_le : G.loss i (deviate x' i b) ≤ G.loss i (deviate x' i (a ⊔ b)) := hb.2 hsup_s
  have hmod := hsub hx i ha.1 hb.1
  have hinc := hid hx hx' hxx' i hb.1 hsup_s le_sup_right
  have heq_sup : G.loss i (deviate x' i (a ⊔ b)) = G.loss i (deviate x' i b) := by linarith
  have heq_inf : G.loss i (deviate x i (a ⊓ b)) = G.loss i (deviate x i a) := by linarith
  refine ⟨⟨hinf_s, fun z hz ↦ ?_⟩, ⟨hsup_s, fun z hz ↦ ?_⟩⟩
  · change G.loss i (deviate x i (a ⊓ b)) ≤ G.loss i (deviate x i z)
    rw [heq_inf]; exact ha.2 hz
  · change G.loss i (deviate x' i (a ⊔ b)) ≤ G.loss i (deviate x' i z)
    rw [heq_sup]; exact hb.2 hz

end LatticeDefinitions

section TarskiEquilibria

variable {ι : Type*} [DecidableEq ι] {E : ι → Type*} [∀ i, CompleteLattice (E i)]

/-- On a complete-lattice profile space, if each best-response set contains `sInf (BR G i x)`
(or `sSup (BR G i x)`), then `x ↦ (fun i ↦ sInf (BR G i x))` and `x ↦ (fun i ↦ sSup (BR G i x))`
are monotone self-maps of `∀ i, E i`, yielding **Tarski's least and greatest Nash equilibria
(`10.17`)** which bracket every Nash equilibrium `x` (`xMin ≤ x ≤ xMax`). -/
@[main_result, folklore]
theorem exists_least_greatest_isNashEquilibrium (G : Game ι E)
    (hprof : ∀ i, G.strategies i = Set.univ)
    (hlat : G.IsSubmodularInOwn) (hid : G.HasIncreasingDifferences)
    (hbr_inf : ∀ x i, sInf (G.bestResponseSet i x) ∈ G.bestResponseSet i x)
    (hbr_sup : ∀ x i, sSup (G.bestResponseSet i x) ∈ G.bestResponseSet i x) :
    ∃ xMin xMax : ∀ i, E i,
      G.IsNashEquilibrium xMin ∧ G.IsNashEquilibrium xMax ∧ xMin ≤ xMax ∧
        ∀ x, G.IsNashEquilibrium x → xMin ≤ x ∧ x ≤ xMax := by
  have huniv_prof : ∀ x : ∀ i, E i, x ∈ G.profiles := fun x ↦
    G.mem_profiles.mpr fun i ↦ by rw [hprof i]; exact Set.mem_univ _
  have hsub_lat : ∀ i, IsSublattice (G.strategies i) := fun i ↦ by
    rw [hprof i]; exact isSublattice_univ
  let brInf : (∀ i, E i) →o (∀ i, E i) := {
    toFun := fun x i ↦ sInf (G.bestResponseSet i x)
    monotone' := fun x x' hxx' i ↦ by
      have ha := hbr_inf x i
      have hb := hbr_inf x' i
      have htop := (topkis_bestResponse_strongSetOrder hsub_lat hlat hid
        (huniv_prof x) (huniv_prof x') hxx' i ha hb).1
      have hle : sInf (G.bestResponseSet i x) ≤
          sInf (G.bestResponseSet i x) ⊓ sInf (G.bestResponseSet i x') := sInf_le htop
      exact le_trans hle inf_le_right }
  let brSup : (∀ i, E i) →o (∀ i, E i) := {
    toFun := fun x i ↦ sSup (G.bestResponseSet i x)
    monotone' := fun x x' hxx' i ↦ by
      have ha := hbr_sup x i
      have hb := hbr_sup x' i
      have htop := (topkis_bestResponse_strongSetOrder hsub_lat hlat hid
        (huniv_prof x) (huniv_prof x') hxx' i ha hb).2
      have hle : sSup (G.bestResponseSet i x) ⊔ sSup (G.bestResponseSet i x') ≤
          sSup (G.bestResponseSet i x') := le_sSup htop
      exact le_trans le_sup_left hle }
  let xMin := OrderHom.lfp brInf
  let xMax := OrderHom.gfp brSup
  have hxMin_fix : brInf xMin = xMin := OrderHom.isFixedPt_lfp brInf
  have hxMax_fix : brSup xMax = xMax := OrderHom.isFixedPt_gfp brSup
  have hxMin_ne : G.IsNashEquilibrium xMin := by
    refine ⟨huniv_prof xMin, fun i y hy ↦ ?_⟩
    have hm : G.loss i (deviate xMin i (sInf (G.bestResponseSet i xMin))) ≤
        G.loss i (deviate xMin i y) := (hbr_inf xMin i).2 hy
    have heq : sInf (G.bestResponseSet i xMin) = xMin i := congrFun hxMin_fix i
    rwa [heq, deviate_self] at hm
  have hxMax_ne : G.IsNashEquilibrium xMax := by
    refine ⟨huniv_prof xMax, fun i y hy ↦ ?_⟩
    have hm : G.loss i (deviate xMax i (sSup (G.bestResponseSet i xMax))) ≤
        G.loss i (deviate xMax i y) := (hbr_sup xMax i).2 hy
    have heq : sSup (G.bestResponseSet i xMax) = xMax i := congrFun hxMax_fix i
    rwa [heq, deviate_self] at hm
  have hbracket : ∀ x, G.IsNashEquilibrium x → xMin ≤ x ∧ x ≤ xMax := by
    intro x hx
    have hxBR : ∀ i, x i ∈ G.bestResponseSet i x := fun i ↦
      ⟨(G.mem_profiles.mp hx.1) i, fun y hy ↦ by
        change G.loss i (deviate x i (x i)) ≤ G.loss i (deviate x i y)
        rw [deviate_self]
        exact hx.2 i y hy⟩
    have hinf_le : brInf x ≤ x := fun i ↦ sInf_le (hxBR i)
    have hle_sup : x ≤ brSup x := fun i ↦ le_sSup (hxBR i)
    exact ⟨OrderHom.lfp_le brInf hinf_le, OrderHom.le_gfp brSup hle_sup⟩
  exact ⟨xMin, xMax, hxMin_ne, hxMax_ne, (hbracket xMax hxMax_ne).1, hbracket⟩

/-- **Finite complete-lattice corollary (`10.17`):** when every player's strategy space is a
nonempty finite linear order (e.g. discrete grid `{0, ..., N}`), own-strategy submodularity and
attained `sInf`/`sSup` best responses are automatic, so `HasIncreasingDifferences` suffices for
least and greatest pure Nash equilibria. -/
@[main_result, folklore]
theorem exists_least_greatest_isNashEquilibrium_of_finite_linearOrder {ι : Type*} [DecidableEq ι]
    {E : ι → Type*} [∀ i, Finite (E i)] [∀ i, CompleteLinearOrder (E i)]
    (G : Game ι E) (hprof : ∀ i, G.strategies i = Set.univ) (hid : G.HasIncreasingDifferences) :
    ∃ xMin xMax : ∀ i, E i,
      G.IsNashEquilibrium xMin ∧ G.IsNashEquilibrium xMax ∧ xMin ≤ xMax ∧
        ∀ x, G.IsNashEquilibrium x → xMin ≤ x ∧ x ≤ xMax := by
  have : ∀ i, Fintype (E i) := fun i ↦ Fintype.ofFinite (E i)
  have hne_br : ∀ x i, (G.bestResponseSet i x).Nonempty := by
    intro x i
    have hset_ne : (Finset.univ : Finset (E i)).Nonempty :=
      ⟨⊥, Finset.mem_univ _⟩
    obtain ⟨b, _, hb_min⟩ := Finset.exists_min_image Finset.univ
      (fun z ↦ G.loss i (deviate x i z)) hset_ne
    refine ⟨b, by rw [hprof i]; exact Set.mem_univ _, fun z _ ↦ hb_min z (Finset.mem_univ z)⟩
  have h_inf : ∀ x i, sInf (G.bestResponseSet i x) ∈ G.bestResponseSet i x := by
    intro x i
    let sFin : Finset (E i) := Set.Finite.toFinset (Set.toFinite (G.bestResponseSet i x))
    have hsFin_ne : sFin.Nonempty := by
      obtain ⟨b, hb⟩ := hne_br x i
      exact ⟨b, (Set.Finite.mem_toFinset _).mpr hb⟩
    have hmin_mem : sFin.min' hsFin_ne ∈ G.bestResponseSet i x :=
      (Set.Finite.mem_toFinset _).mp (Finset.min'_mem sFin hsFin_ne)
    have heq : sInf (G.bestResponseSet i x) = sFin.min' hsFin_ne := by
      refine le_antisymm (sInf_le hmin_mem) (le_sInf fun z hz ↦ ?_)
      exact Finset.min'_le sFin z ((Set.Finite.mem_toFinset _).mpr hz)
    rwa [heq]
  have h_sup : ∀ x i, sSup (G.bestResponseSet i x) ∈ G.bestResponseSet i x := by
    intro x i
    let sFin : Finset (E i) := Set.Finite.toFinset (Set.toFinite (G.bestResponseSet i x))
    have hsFin_ne : sFin.Nonempty := by
      obtain ⟨b, hb⟩ := hne_br x i
      exact ⟨b, (Set.Finite.mem_toFinset _).mpr hb⟩
    have hmax_mem : sFin.max' hsFin_ne ∈ G.bestResponseSet i x :=
      (Set.Finite.mem_toFinset _).mp (Finset.max'_mem sFin hsFin_ne)
    have heq : sSup (G.bestResponseSet i x) = sFin.max' hsFin_ne := by
      refine le_antisymm (sSup_le fun z hz ↦ ?_) (le_sSup hmax_mem)
      exact Finset.le_max' sFin z ((Set.Finite.mem_toFinset _).mpr hz)
    rwa [heq]
  exact G.exists_least_greatest_isNashEquilibrium hprof (isSubmodularInOwn_of_linearOrder G)
    hid h_inf h_sup

end TarskiEquilibria

section SubstitutesAndComparativeStatics

/-- Order-dualizes the second player's type in a two-player (`Bool`) game. -/
def DualSecond (E : Bool → Type*) : Bool → Type _
  | false => E false
  | true => OrderDual (E true)

instance instLatticeDualSecond (E : Bool → Type*) [∀ b, Lattice (E b)] :
    ∀ b, Lattice (DualSecond E b)
  | false => inferInstanceAs (Lattice (E false))
  | true => inferInstanceAs (Lattice (OrderDual (E true)))

/-- Order-dualizing the second player in a two-player (`Bool`) game converts strategic
substitutes (`HasDecreasingDifferences`) into strategic complements (`HasIncreasingDifferences`). -/
@[main_result, folklore]
theorem twoPlayer_strategicSubstitutes_to_complements
    {E : Bool → Type*} [∀ b, Lattice (E b)]
    (G : Game Bool E) (hprof : ∀ b, G.strategies b = Set.univ)
    (hdec : G.HasDecreasingDifferences) :
    let G' : Game Bool (DualSecond E) := {
      strategies := fun _ ↦ Set.univ
      loss := fun b x ↦ G.loss b (fun j ↦ match j with
        | false => x false
        | true => OrderDual.ofDual (x true)) }
    G'.HasIncreasingDifferences := by
  intro G' x x' _ _ hxx' i a b _ _ hab
  have hmem_strat : ∀ (j : Bool) (z : E j), z ∈ G.strategies j := fun j z ↦ by
    rw [hprof j]; exact Set.mem_univ _
  cases i
  · let y : ∀ j, E j := fun j ↦ match j with
      | false => x false
      | true => OrderDual.ofDual (x' true)
    let y' : ∀ j, E j := fun j ↦ match j with
      | false => x false
      | true => OrderDual.ofDual (x true)
    have hy_le : ∀ j, y j ≤ y' j := by
      intro j; cases j
      · exact le_rfl
      · exact hxx' true
    have hdec' := hdec (G.mem_profiles.mpr fun j ↦ hmem_strat j _)
      (G.mem_profiles.mpr fun j ↦ hmem_strat j _) hy_le false
      (hmem_strat false a) (hmem_strat false b) hab
    have hL : ∀ z : E false,
        G'.loss false (deviate x' false z) = G.loss false (deviate y false z) := fun z ↦ by
      dsimp only [G']
      refine congrArg (G.loss false) (funext fun j ↦ ?_)
      cases j
      · exact (deviate_same x' false (z : DualSecond E false)).trans (deviate_same y false z).symm
      · exact (congrArg OrderDual.ofDual
          (deviate_of_ne x' (by decide : (true : Bool) ≠ false) (z : DualSecond E false))).trans
          (deviate_of_ne y (by decide : (true : Bool) ≠ false) z).symm
    have hR : ∀ z : E false,
        G'.loss false (deviate x false z) = G.loss false (deviate y' false z) := fun z ↦ by
      dsimp only [G']
      refine congrArg (G.loss false) (funext fun j ↦ ?_)
      cases j
      · exact (deviate_same x false (z : DualSecond E false)).trans (deviate_same y' false z).symm
      · exact (congrArg OrderDual.ofDual
          (deviate_of_ne x (by decide : (true : Bool) ≠ false) (z : DualSecond E false))).trans
          (deviate_of_ne y' (by decide : (true : Bool) ≠ false) z).symm
    rw [hL b, hL a, hR b, hR a]
    exact hdec'
  · let y : ∀ j, E j := fun j ↦ match j with
      | false => x false
      | true => OrderDual.ofDual (x true)
    let y' : ∀ j, E j := fun j ↦ match j with
      | false => x' false
      | true => OrderDual.ofDual (x true)
    have hy_le : ∀ j, y j ≤ y' j := by
      intro j; cases j
      · exact hxx' false
      · exact le_rfl
    have hab' : (OrderDual.ofDual (b : (E true)ᵒᵈ) : E true) ≤
        OrderDual.ofDual (a : (E true)ᵒᵈ) := hab
    have hdec' := hdec (G.mem_profiles.mpr fun j ↦ hmem_strat j _)
      (G.mem_profiles.mpr fun j ↦ hmem_strat j _) hy_le true
      (hmem_strat true (OrderDual.ofDual b)) (hmem_strat true (OrderDual.ofDual a)) hab'
    have hL : ∀ z : OrderDual (E true),
        G'.loss true (deviate x' true z) = G.loss true (deviate y' true (OrderDual.ofDual z)) :=
      fun z ↦ by
        dsimp only [G']
        refine congrArg (G.loss true) (funext fun j ↦ ?_)
        cases j
        · exact (deviate_of_ne x' (by decide : (false : Bool) ≠ true) z).trans
            (deviate_of_ne y' (by decide : (false : Bool) ≠ true) (OrderDual.ofDual z)).symm
        · exact (congrArg OrderDual.ofDual (deviate_same x' true z)).trans
            (deviate_same y' true (OrderDual.ofDual z)).symm
    have hR : ∀ z : OrderDual (E true),
        G'.loss true (deviate x true z) = G.loss true (deviate y true (OrderDual.ofDual z)) :=
      fun z ↦ by
        dsimp only [G']
        refine congrArg (G.loss true) (funext fun j ↦ ?_)
        cases j
        · exact (deviate_of_ne x (by decide : (false : Bool) ≠ true) z).trans
            (deviate_of_ne y (by decide : (false : Bool) ≠ true) (OrderDual.ofDual z)).symm
        · exact (congrArg OrderDual.ofDual (deviate_same x true z)).trans
            (deviate_same y true (OrderDual.ofDual z)).symm
    rw [hL b, hL a, hR b, hR a]
    linarith

/-- Monotone least best-response `OrderHom` on `∀ i, E i`. -/
def brInfHom {ι : Type*} [DecidableEq ι] {E : ι → Type*} [∀ i, CompleteLattice (E i)]
    (G : Game ι E) (hprof : ∀ i, G.strategies i = Set.univ)
    (hsub : G.IsSubmodularInOwn) (hid : G.HasIncreasingDifferences)
    (hbr_inf : ∀ x i, sInf (G.bestResponseSet i x) ∈ G.bestResponseSet i x) :
    (∀ i, E i) →o (∀ i, E i) where
  toFun x i := sInf (G.bestResponseSet i x)
  monotone' x x' hxx' i := by
    have huniv : ∀ u : ∀ j, E j, u ∈ G.profiles :=
      fun u ↦ G.mem_profiles.mpr fun j ↦ by rw [hprof j]; exact Set.mem_univ _
    have hlat : ∀ j, IsSublattice (G.strategies j) :=
      fun j ↦ by rw [hprof j]; exact isSublattice_univ
    have htop := (topkis_bestResponse_strongSetOrder hlat hsub hid
      (huniv x) (huniv x') hxx' i (hbr_inf x i) (hbr_inf x' i)).1
    exact le_trans (sInf_le htop) inf_le_right

/-- Monotone greatest best-response `OrderHom` on `∀ i, E i`. -/
def brSupHom {ι : Type*} [DecidableEq ι] {E : ι → Type*} [∀ i, CompleteLattice (E i)]
    (G : Game ι E) (hprof : ∀ i, G.strategies i = Set.univ)
    (hsub : G.IsSubmodularInOwn) (hid : G.HasIncreasingDifferences)
    (hbr_sup : ∀ x i, sSup (G.bestResponseSet i x) ∈ G.bestResponseSet i x) :
    (∀ i, E i) →o (∀ i, E i) where
  toFun x i := sSup (G.bestResponseSet i x)
  monotone' x x' hxx' i := by
    have huniv : ∀ u : ∀ j, E j, u ∈ G.profiles :=
      fun u ↦ G.mem_profiles.mpr fun j ↦ by rw [hprof j]; exact Set.mem_univ _
    have hlat : ∀ j, IsSublattice (G.strategies j) :=
      fun j ↦ by rw [hprof j]; exact isSublattice_univ
    have htop := (topkis_bestResponse_strongSetOrder hlat hsub hid
      (huniv x) (huniv x') hxx' i (hbr_sup x i) (hbr_sup x' i)).2
    exact le_trans le_sup_left (le_sSup htop)

/-- **Monotone comparative statics (`10.17`, `10.18`):**
For a parameterized family `G θ` on complete lattices `E i` where each `G θ` has submodular own
losses and strategic complements, if raising `θ₁ ≤ θ₂` decreases the marginal loss of raising
`a ≤ b` (increasing differences in `(x_i, θ)`), then both the least and greatest Nash equilibria
shift monotonically upward: `xMin θ₁ ≤ xMin θ₂` and `xMax θ₁ ≤ xMax θ₂`. -/
@[main_result, folklore]
theorem comparativeStatics_least_greatest {Θ ι : Type*} [Preorder Θ] [DecidableEq ι]
    {E : ι → Type*} [∀ i, CompleteLattice (E i)]
    (G : Θ → Game ι E)
    (hprof : ∀ θ i, (G θ).strategies i = Set.univ)
    (hsub : ∀ θ, (G θ).IsSubmodularInOwn)
    (hid : ∀ θ, (G θ).HasIncreasingDifferences)
    (hcross : ∀ ⦃θ₁ θ₂ : Θ⦄, θ₁ ≤ θ₂ → ∀ ⦃x : ∀ j, E j⦄, ∀ i, ∀ ⦃a b : E i⦄, a ≤ b →
      (G θ₂).loss i (deviate x i b) - (G θ₂).loss i (deviate x i a) ≤
        (G θ₁).loss i (deviate x i b) - (G θ₁).loss i (deviate x i a))
    (hbr_inf : ∀ θ x i, sInf ((G θ).bestResponseSet i x) ∈ (G θ).bestResponseSet i x)
    (hbr_sup : ∀ θ x i, sSup ((G θ).bestResponseSet i x) ∈ (G θ).bestResponseSet i x)
    {θ₁ θ₂ : Θ} (hθ : θ₁ ≤ θ₂) :
    let xMin : Θ → (∀ i, E i) := fun θ ↦
      OrderHom.lfp (brInfHom (G θ) (hprof θ) (hsub θ) (hid θ) (hbr_inf θ))
    let xMax : Θ → (∀ i, E i) := fun θ ↦
      OrderHom.gfp (brSupHom (G θ) (hprof θ) (hsub θ) (hid θ) (hbr_sup θ))
    xMin θ₁ ≤ xMin θ₂ ∧ xMax θ₁ ≤ xMax θ₂ := by
  intro xMin xMax
  constructor
  · refine OrderHom.lfp_le _ fun i ↦ ?_
    have h1 := hbr_inf θ₁ (xMin θ₂) i
    have h2 := hbr_inf θ₂ (xMin θ₂) i
    have hfix : sInf ((G θ₂).bestResponseSet i (xMin θ₂)) = xMin θ₂ i :=
      congrFun (OrderHom.isFixedPt_lfp
        (brInfHom (G θ₂) (hprof θ₂) (hsub θ₂) (hid θ₂) (hbr_inf θ₂))) i
    let a := sInf ((G θ₁).bestResponseSet i (xMin θ₂))
    let b := sInf ((G θ₂).bestResponseSet i (xMin θ₂))
    have ha_mem : a ⊓ b ∈ (G θ₁).strategies i := by rw [hprof θ₁ i]; exact Set.mem_univ _
    have hb_mem : a ⊔ b ∈ (G θ₂).strategies i := by rw [hprof θ₂ i]; exact Set.mem_univ _
    have ha_le : (G θ₁).loss i (deviate (xMin θ₂) i a) ≤
        (G θ₁).loss i (deviate (xMin θ₂) i (a ⊓ b)) := h1.2 ha_mem
    have hb_le : (G θ₂).loss i (deviate (xMin θ₂) i b) ≤
        (G θ₂).loss i (deviate (xMin θ₂) i (a ⊔ b)) := h2.2 hb_mem
    have huniv1 : xMin θ₂ ∈ (G θ₁).profiles :=
      (G θ₁).mem_profiles.mpr fun j ↦ by rw [hprof θ₁ j]; exact Set.mem_univ _
    have hmod := hsub θ₁ huniv1 i h1.1 (b := b) (by rw [hprof θ₁ i]; exact Set.mem_univ _)
    have hc := hcross hθ (x := xMin θ₂) i (le_sup_right : b ≤ a ⊔ b)
    have heq_inf : (G θ₁).loss i (deviate (xMin θ₂) i (a ⊓ b)) =
        (G θ₁).loss i (deviate (xMin θ₂) i a) := by linarith
    have hbr_inf1 : a ⊓ b ∈ (G θ₁).bestResponseSet i (xMin θ₂) := by
      refine ⟨ha_mem, fun z _ ↦ ?_⟩
      change (G θ₁).loss i (deviate (xMin θ₂) i (a ⊓ b)) ≤ (G θ₁).loss i (deviate (xMin θ₂) i z)
      rw [heq_inf]
      exact h1.2 (by rw [hprof θ₁ i]; exact Set.mem_univ _)
    exact (le_trans (sInf_le hbr_inf1) inf_le_right).trans_eq hfix
  · refine OrderHom.le_gfp _ fun i ↦ ?_
    have h1 := hbr_sup θ₁ (xMax θ₁) i
    have h2 := hbr_sup θ₂ (xMax θ₁) i
    have hfix : sSup ((G θ₁).bestResponseSet i (xMax θ₁)) = xMax θ₁ i :=
      congrFun (OrderHom.isFixedPt_gfp
        (brSupHom (G θ₁) (hprof θ₁) (hsub θ₁) (hid θ₁) (hbr_sup θ₁))) i
    let a := sSup ((G θ₁).bestResponseSet i (xMax θ₁))
    let b := sSup ((G θ₂).bestResponseSet i (xMax θ₁))
    have ha_mem : a ⊓ b ∈ (G θ₁).strategies i := by rw [hprof θ₁ i]; exact Set.mem_univ _
    have hb_mem : a ⊔ b ∈ (G θ₂).strategies i := by rw [hprof θ₂ i]; exact Set.mem_univ _
    have ha_le : (G θ₁).loss i (deviate (xMax θ₁) i a) ≤
        (G θ₁).loss i (deviate (xMax θ₁) i (a ⊓ b)) := h1.2 ha_mem
    have hb_le : (G θ₂).loss i (deviate (xMax θ₁) i b) ≤
        (G θ₂).loss i (deviate (xMax θ₁) i (a ⊔ b)) := h2.2 hb_mem
    have huniv1 : xMax θ₁ ∈ (G θ₁).profiles :=
      (G θ₁).mem_profiles.mpr fun j ↦ by rw [hprof θ₁ j]; exact Set.mem_univ _
    have hmod := hsub θ₁ huniv1 i h1.1 (b := b) (by rw [hprof θ₁ i]; exact Set.mem_univ _)
    have hc := hcross hθ (x := xMax θ₁) i (le_sup_right : b ≤ a ⊔ b)
    have heq_sup : (G θ₂).loss i (deviate (xMax θ₁) i (a ⊔ b)) =
        (G θ₂).loss i (deviate (xMax θ₁) i b) := by linarith
    have hbr_sup2 : a ⊔ b ∈ (G θ₂).bestResponseSet i (xMax θ₁) := by
      refine ⟨hb_mem, fun z _ ↦ ?_⟩
      change (G θ₂).loss i (deviate (xMax θ₁) i (a ⊔ b)) ≤ (G θ₂).loss i (deviate (xMax θ₁) i z)
      rw [heq_sup]
      exact h2.2 (by rw [hprof θ₂ i]; exact Set.mem_univ _)
    exact hfix.symm.le.trans (le_trans le_sup_left (le_sSup hbr_sup2))

end SubstitutesAndComparativeStatics

end OptimizationDynamics.Game
