import Green51SharedCoordinates
import Green51SixBlockFamilies
import Green51TaggedMatchings

/-! # Matching expansion limits the number of shared coordinates -/

open Finset Green51CircuitMatching
namespace Green51SixBlocks
variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]

theorem factor_signal (Q : ι → Edge → Finset β) (x : ι → State) (z : β) :
    signal (pack (fun b => factor (x b).1)) (fun p : Row ι => Q p.1 p.2)
      (fun p => tag (x p.1) p.2) z = ∑ b, block_signal Q b (x b) z := by
  rw [signal, pack, sum_sigma]
  apply sum_congr rfl
  intro b _
  simp only [factor, block_signal, localTag, decide_eq_true_eq]
  rw [sum_image]
  intro j _ k _ h
  exact congrArg Prod.snd h

/-- Every assignment of nonzero two-bit tags occupies three coordinates per block. -/
theorem state_support (Z : Finset β) (Q : ι → Edge → Finset β) (sub : ∀ b e, Q b e ⊆ Z)
    (grow : Expands Q) (x : ι → State) :
    3 * Fintype.card ι ≤ (Z.filter (fun z => (∑ b, block_signal Q b (x b) z) ≠ 0)).card := by
  let M := pack fun b => factor (x b).1
  have hm : IsBlockMatching M := pack_matching _ (fun b => (factor_eq _).2)
  have h := signal_support Z M (fun p : Row ι => Q p.1 p.2) (fun p => tag (x p.1) p.2)
    (fun p _ => sub p.1 p.2) (fun p hp => selected_tag_ne _ _ (mem_sigma.mp hp).2)
    (fun T ht => grow T (matching_subset hm ht))
  simpa only [M, factor_pack_card, factor_signal] using h

theorem excess_controls_shared (Z : Finset β) (Q : ι → Edge → Finset β) (sub : ∀ b e, Q b e ⊆ Z)
    (grow : Expands Q) : 3 * Fintype.card ι ≤ Z.card ∧
      (shared Z Q).card ≤ 900 * (Z.card - 3 * Fintype.card ι) := by
  classical
  have support := state_support Z Q sub grow
  constructor
  · exact (support (fun _ => (0, false, 0))).trans (card_le_card (filter_subset _ _))
  apply shared_bound
  intro x
  let f (z) := ∑ b, block_signal Q b (x b) z
  let A := Z.filter fun z => f z=0
  let B := Z.filter fun z => f z ≠ 0
  have dj : Disjoint A B := disjoint_left.mpr (fun z ha hb => (mem_filter.mp hb).2 (mem_filter.mp ha).2)
  have both : A ∪ B ⊆ Z := union_subset (filter_subset _ _) (filter_subset _ _)
  have part := card_le_card both
  rw [card_union_of_disjoint dj] at part
  have hit := support x
  change 3 * Fintype.card ι ≤ B.card at hit
  change A.card ≤ Z.card - 3 * Fintype.card ι
  omega

end Green51SixBlocks
#print axioms Green51SixBlocks.factor_signal
#print axioms Green51SixBlocks.state_support
#print axioms Green51SixBlocks.excess_controls_shared
