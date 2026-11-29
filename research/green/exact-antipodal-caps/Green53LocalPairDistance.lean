import Green53UnpairedShiftSites

/-! # Counting mismatches on the complete pairs and the disjoint fixed sites -/

open scoped Pointwise

open Finset Green53BasisHoles Green53PairedComplements
namespace Green53ExactMedianCaps
open scoped Classical

theorem distance_parts {n : ℕ} (y z c : Cube n) (T : Finset (Fin n))
    (out : T ⊆ remainder_sites y) (fixed : ∀ j∈T,z j ≠ c j)
    (hit : ∀ k∈flipped_pairs y, z (first_slot k) ≠ c (first_slot k) ∨
      z (second_slot k) ≠ c (second_slot k)) :
    (flipped_pairs y).card + T.card ≤ hammingDist z c := by
  classical
  let f (k : Fin (n/2)) := if z (first_slot k)=c (first_slot k) then second_slot k else first_slot k
  have inj : Function.Injective f := by
    intro k l e
    dsimp [f] at e
    split_ifs at e with hk hl hl
    · exact second_injective e
    · exact (separate_slots _ _ e.symm).elim
    · exact (separate_slots _ _ e).elim
    · exact first_injective e
  have inside : (flipped_pairs y).image f ⊆ paired_sites y := by
    intro j hj
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    dsimp [f]
    split_ifs
    · exact mem_union_right _ (mem_image.mpr ⟨k,hk,rfl⟩)
    · exact mem_union_left _ (mem_image.mpr ⟨k,hk,rfl⟩)
  have dis : Disjoint ((flipped_pairs y).image f) T := by
    rw [disjoint_left]
    exact fun j hj ht => (mem_compl.mp (out ht)) (inside hj)
  have cover : (flipped_pairs y).image f ∪ T ⊆ univ.filter (fun j => z j ≠ c j) := by
    intro j hj
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp hj with h|h
    · obtain ⟨k,hk,rfl⟩ := mem_image.mp h
      dsimp [f]
      split_ifs with he
      · exact (hit k hk).resolve_left (fun nh => nh he)
      · exact he
    · exact fixed _ h
  simpa only [card_union_of_disjoint dis,card_image_of_injective _ inj,hammingDist] using card_le_card cover

theorem sharp_pair_arithmetic {n : ℕ} (y : Cube n) :
    (n+(zeros y).card)/2 = (flipped_pairs y).card+(zeros y).card+
      ((remainder_sites y) \ zeros y).card/2 := by
  have a := card_compl_add_card (paired_sites y)
  rw [paired_card,Fintype.card_fin] at a
  have b := card_sdiff_add_card_eq_card (zero_remainder y)
  change _+(zeros y).card=(remainder_sites y).card at b
  change (remainder_sites y).card+_=n at a
  omega

end Green53ExactMedianCaps

#print axioms Green53ExactMedianCaps.distance_parts
#print axioms Green53ExactMedianCaps.sharp_pair_arithmetic
