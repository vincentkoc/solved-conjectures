import Green51SharedCoordinates
import Green51SixBlockFamilies
import Green51TwoBitExpansion

/-! # Distributing the parity support among blocks -/

open Finset Green51CircuitMatching Green53ParityThreshold
namespace Green51SixBlocks
variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]

def exclusive (Z : Finset β) (Q : ι → Edge → Finset β) (b : ι) : Finset β :=
  Z.filter fun z => (∃ e : Edge, z ∈ Q b e) ∧ ∀ c, c ≠ b → ∀ e : Edge, z ∉ Q c e

theorem exclusive_budget (Z : Finset β) (Q : ι → Edge → Finset β) :
    ∑ b, (exclusive Z Q b).card ≤ Z.card := by
  classical
  have dis : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint (exclusive Z Q) := by
    intro b _ c _ ne
    apply disjoint_left.mpr
    intro z hb hc
    obtain ⟨e, he⟩ := (mem_filter.mp hc).2.1
    exact (mem_filter.mp hb).2.2 c ne.symm e he
  rw [← card_biUnion dis]
  exact card_le_card (biUnion_subset.mpr (fun b _ => filter_subset _ _))

private theorem exclusive_bit (Z : Finset β) (Q : ι → Edge → Finset β) (M : ι → Finset Edge)
    {b : ι} {z : β} (hz : z ∈ exclusive Z Q b)
    (hit : z ∈ bits (fun p : Row ι => Q p.1 p.2) (pack M)) :
    z ∈ bits (fun e => Q b e ∩ exclusive Z Q b) (M b) := by
  have expr := bits_indicator (fun p : Row ι => Q p.1 p.2) (pack M) z
  rw [if_pos hit] at expr
  simp only [pack, sum_sigma] at expr
  let f (c : ι) := ∑ e ∈ M c, if z ∈ Q c e then (1 : F) else 0
  have other (c : ι) (ne : c ≠ b) : f c=0 :=
    sum_eq_zero (fun e _ => if_neg ((mem_filter.mp hz).2.2 c ne e))
  have one : (∑ c, f c) = f b := sum_eq_single b (fun c _ ne => other c ne)
    (fun absent => (absent (mem_univ _)).elim)
  change 1=∑ c, f c at expr
  rw [one] at expr
  have rowBit := bits_indicator (fun e => Q b e ∩ exclusive Z Q b) (M b) z
  simp only [mem_inter, hz, and_true] at rowBit
  by_contra nh
  rw [if_neg nh] at rowBit
  exact zero_ne_one (rowBit.trans expr.symm)

theorem support_budget (Z : Finset β) (Q : ι → Edge → Finset β) (sub : ∀ b e, Q b e ⊆ Z)
    (M : ι → Finset Edge) :
    (bits (fun p : Row ι => Q p.1 p.2) (pack M)).card ≤ (shared Z Q).card+
      ∑ b, (bits (fun e => Q b e ∩ exclusive Z Q b) (M b)).card := by
  classical
  let A (b : ι) := bits (fun e => Q b e ∩ exclusive Z Q b) (M b)
  have incl : bits (fun p : Row ι => Q p.1 p.2) (pack M) ⊆ shared Z Q ∪ univ.biUnion A := by
    intro z hit
    by_cases share : z ∈ shared Z Q
    · exact mem_union_left _ share
    obtain ⟨p, _, hp⟩ := mem_biUnion.mp (bits_subset _ _ hit)
    have hz := sub p.1 p.2 hp
    have own : z ∈ exclusive Z Q p.1 := by
      apply mem_filter.mpr
      refine ⟨hz, ⟨p.2, hp⟩,?_⟩
      intro c ne j hj
      exact share (mem_filter.mpr ⟨hz, p.1, c, ne.symm, ⟨p.2, hp⟩, j, hj⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨p.1, mem_univ _, exclusive_bit Z Q M own hit⟩)
  exact (card_le_card incl).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))

end Green51SixBlocks
#print axioms Green51SixBlocks.exclusive
#print axioms Green51SixBlocks.exclusive_budget
#print axioms Green51SixBlocks.support_budget
