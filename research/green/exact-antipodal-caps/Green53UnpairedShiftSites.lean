import Green53SingleBallPairBudget

/-! # Free pairs of changed bits and the remaining coordinates -/

open scoped Pointwise

open Finset Green53BasisHoles Green53PairedComplements
namespace Green53ExactMedianCaps
open scoped Classical

def flipped_pairs {n : ℕ} (y : Cube n) :=
  univ.filter fun k : Fin (n/2) => y (first_slot k)=1 ∧ y (second_slot k)=1

def paired_sites {n : ℕ} (y : Cube n) :=
  (flipped_pairs y).image first_slot ∪ (flipped_pairs y).image second_slot

def remainder_sites {n : ℕ} (y : Cube n) := (paired_sites y)ᶜ

theorem paired_card {n : ℕ} (y : Cube n) :
    (paired_sites y).card=2*(flipped_pairs y).card := by
  have dis : Disjoint ((flipped_pairs y).image first_slot) ((flipped_pairs y).image second_slot) := by
    rw [disjoint_left]
    intro j hj hj'
    obtain ⟨k,_,rfl⟩ := mem_image.mp hj
    obtain ⟨l,_,eqn⟩ := mem_image.mp hj'
    exact separate_slots k l eqn.symm
  rw [paired_sites,card_union_of_disjoint dis,card_image_of_injective _ first_injective,
    card_image_of_injective _ second_injective]
  omega

theorem zero_remainder {n : ℕ} (y : Cube n) : zeros y ⊆ remainder_sites y := by
  classical
  intro j hj
  have h := (mem_filter.mp hj).2
  apply mem_compl.mpr
  intro h'
  rcases mem_union.mp h' with h'|h'
  · obtain ⟨k,hk,rfl⟩ := mem_image.mp h'
    exact zero_ne_one (h.symm.trans (mem_filter.mp hk).2.1)
  · obtain ⟨k,hk,rfl⟩ := mem_image.mp h'
    exact zero_ne_one (h.symm.trans (mem_filter.mp hk).2.2)

theorem remainder_budget {n : ℕ} (y : Cube n) : (remainder_sites y).card≤2*(zeros y).card+1 := by
  classical
  let bad := (flipped_pairs y)ᶜ
  let f (k : Fin (n/2)) := if y (first_slot k)=0 then first_slot k else second_slot k
  have few : bad.card ≤ (zeros y).card := by
    apply card_le_card_of_injOn f
    · intro k hk
      have h : ¬(y (first_slot k)=1 ∧ y (second_slot k)=1) := by
        simpa [bad,flipped_pairs] using hk
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      dsimp [f]
      split_ifs with hz
      · exact hz
      · exact (show ∀ a b : ZMod 2,¬(a=1 ∧ b=1) → a≠0 → b=0 from by decide) _ _ h hz
    · intro k _ l _ eqn
      dsimp [f] at eqn
      split_ifs at eqn with hk hl hl
      · exact first_injective eqn
      · exact (separate_slots _ _ eqn).elim
      · exact (separate_slots _ _ eqn.symm).elim
      · exact second_injective eqn
  have total := card_compl_add_card (flipped_pairs y)
  have sites := card_compl_add_card (paired_sites y)
  simp only [Fintype.card_fin] at total sites
  change ((flipped_pairs y)ᶜ).card ≤ _ at few
  rw [paired_card] at sites
  unfold remainder_sites
  omega

end Green53ExactMedianCaps

#print axioms Green53ExactMedianCaps.flipped_pairs
#print axioms Green53ExactMedianCaps.paired_sites
#print axioms Green53ExactMedianCaps.remainder_sites
#print axioms Green53ExactMedianCaps.paired_card
#print axioms Green53ExactMedianCaps.zero_remainder
#print axioms Green53ExactMedianCaps.remainder_budget
