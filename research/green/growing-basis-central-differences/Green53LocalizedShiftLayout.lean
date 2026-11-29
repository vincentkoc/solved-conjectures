import Green53ShiftCoordinateBins

/-! # The relative rank block for one coordinate bin in each ordinary row -/

open scoped Pointwise

open Finset Green53BasisHoles Green53PairedComplements
namespace Green53GrowingShiftPairs
open scoped Classical

def special_coordinates {K n : ℕ} (o : Option (Fin K)) (E : Finset (Fin n)) : Finset (Fin K × Fin n) :=
  (univ.filter fun i => some i=o) ×ˢ E

def layout_core {K n M : ℕ} [NeZero M] (o : Option (Fin K)) (f : Fin K → Fin M) (E : Finset (Fin n)) :=
  (core_at n o ∪ labelled_sites (fun i => shift_bin n (f i))) ∪ special_coordinates o E

theorem layout_core_card {K n M : ℕ} [NeZero M] (o : Option (Fin K)) (f : Fin K → Fin M)
    (E : Finset (Fin n)) : (layout_core o f E).card ≤ n/2+K*(n/M+1)+E.card := by
  have extra : (special_coordinates o E).card≤E.card := by
    cases o with
    | none => simp [special_coordinates]
    | some i =>
      have row : (univ.filter fun j : Fin K => some j=some i)={i} := by ext j; simp
      rw [special_coordinates,row,card_product,card_singleton,one_mul]
  have bins : (labelled_sites (fun i => shift_bin n (f i))).card ≤ K*(n/M+1) := by
    rw [sites_card]
    simpa using sum_le_sum (s:=univ) (fun i _ => bin_size n (f i))
  exact (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add (core_at_card n o) bins)) extra)

theorem in_ordinary_core {K n M : ℕ} [NeZero M] (o : Option (Fin K)) (f : Fin K → Fin M)
    (E : Finset (Fin n)) {i j} (h : j∈shift_bin n (f i)) : (i,j)∈layout_core o f E :=
  mem_union_left _ (mem_union_right _ ((mem_labelled_sites _ i j).mpr h))

theorem in_special_core {K n M : ℕ} [NeZero M] (o : Option (Fin K)) (f : Fin K → Fin M)
    (E : Finset (Fin n)) {i j} (hi : some i=o) (h : j∈baseline n ∪ E) : (i,j)∈layout_core o f E := by
  rcases mem_union.mp h with h|h
  · exact mem_union_left _ (mem_union_left _ ((mem_labelled_sites _ i j).mpr (by simpa [fixed_part,hi] using h)))
  · exact mem_union_right _ (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,hi⟩,h⟩)

end Green53GrowingShiftPairs

#print axioms Green53GrowingShiftPairs.special_coordinates
#print axioms Green53GrowingShiftPairs.layout_core
#print axioms Green53GrowingShiftPairs.layout_core_card
#print axioms Green53GrowingShiftPairs.in_ordinary_core
#print axioms Green53GrowingShiftPairs.in_special_core
