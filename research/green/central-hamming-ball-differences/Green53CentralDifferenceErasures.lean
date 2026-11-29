import Green53TypicalCentralDifferences

/-! # The uncovered set still has every difference after arbitrary erasures -/

open scoped Pointwise

open Finset Green53BasisHoles
namespace Green53PairedComplements
open scoped Classical

def uncovered {K n : ℕ} (b : Fin K → Frame n) (c : Fin K → Cube n) (R : ℕ) : Set (Cube n) :=
  {x | ∀ i, R<hammingDist (b i x) (b i (c i))}

theorem erase_two_endpoints {n : ℕ} (A T : Finset (Cube n)) (y : Cube n) :
    A.card ≤ ((A.filter fun x => x∉T ∧ x+y∉T).card)+2*T.card := by
  classical
  let E := T ∪ T.image (fun x => x+y)
  have cover : A ⊆ (A.filter fun x => x∉T ∧ x+y∉T) ∪ E := by
    intro x hx
    by_cases one : x∈T
    · exact mem_union_right _ (mem_union_left _ one)
    by_cases two : x+y∈T
    · exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨x+y,two,by rw [add_assoc,ZModModule.add_self,add_zero]⟩))
    exact mem_union_left _ (mem_filter.mpr ⟨hx,one,two⟩)
  have ec : E.card≤2*T.card := (card_union_le _ _).trans (by have := card_image_le (f:=fun x : Cube n => x+y) (s:=T); omega)
  exact (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add_left ec _))

theorem stable_doubles {K n : ℕ} {b : Fin K → Frame n} (good : rich_differences b)
    (c : Fin K → Cube n) (C : Set (Cube n)) (contains : uncovered b c (n/2-1) ⊆ C)
    (T : Finset (Cube n)) (small : 2*T.card<2^(n/4)) :
    (C \ (T : Set (Cube n))) + (C \ (T : Set (Cube n))) = Set.univ := by
  classical
  apply Set.eq_univ_of_forall
  intro y
  let A := witnesses b (fun i => b i (c i)) y (n/2-1)
  have num : 2^(n/4)≤A.card := good c y
  have cnt := erase_two_endpoints A T y
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<(A.filter fun x => x∉T ∧ x+y∉T).card by omega)
  obtain ⟨original,left,right⟩ := mem_filter.mp hx
  have terms := (mem_filter.mp original).2
  exact ⟨x,⟨contains (fun i => (terms i).1),left⟩,x+y,⟨contains (fun i => (terms i).2),right⟩,
    by change x+(x+y)=y; rw [←add_assoc,ZModModule.add_self,zero_add]⟩

end Green53PairedComplements

#print axioms Green53PairedComplements.uncovered
#print axioms Green53PairedComplements.erase_two_endpoints
#print axioms Green53PairedComplements.stable_doubles
