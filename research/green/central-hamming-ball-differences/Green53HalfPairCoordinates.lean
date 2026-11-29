import Green53SparseCoordinateUniformity

/-! # Disjoint coordinate pairs and mixed pairs of a shift -/

open scoped Pointwise

open Finset Green53BasisHoles
namespace Green53PairedComplements

local notation "F" => ZMod 2

def first_slot {n : ℕ} (k : Fin (n/2)) : Fin n := ⟨2*k.val,by omega⟩
def second_slot {n : ℕ} (k : Fin (n/2)) : Fin n := ⟨2*k.val+1,by omega⟩

theorem first_injective {n : ℕ} : Function.Injective (first_slot (n:=n)) := by
  intro k l h
  have eqn := congrArg Fin.val h
  apply Fin.ext
  dsimp [first_slot] at eqn
  omega

theorem second_injective {n : ℕ} : Function.Injective (second_slot (n:=n)) := by
  intro k l h
  have eqn := congrArg Fin.val h
  apply Fin.ext
  dsimp [second_slot] at eqn
  omega

theorem separate_slots {n : ℕ} (k l : Fin (n/2)) : first_slot k ≠ second_slot l := by
  intro h
  have eqn := congrArg Fin.val h
  dsimp [first_slot,second_slot] at eqn
  omega

def mixed_pairs {n : ℕ} (y : Cube n) :=
  univ.filter fun k : Fin (n/2) => y (first_slot k) ≠ y (second_slot k)

theorem mixed_count {n : ℕ} (y : Cube n) :
    (mixed_pairs y).card ≤ (univ.filter fun j => y j = 0).card := by
  classical
  let f (k : Fin (n/2)) := if y (first_slot k)=0 then first_slot k else second_slot k
  apply card_le_card_of_injOn f
  · intro k hk
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    have ne := (mem_filter.mp hk).2
    dsimp [f]
    split_ifs with zero
    · exact zero
    · exact (show ∀ a b : F, a≠b → a≠0 → b=0 from by decide) _ _ ne zero
  · intro k _ l _ h
    dsimp [f] at h
    split_ifs at h with hk hl hl
    · exact first_injective h
    · exact False.elim (separate_slots _ _ h)
    · exact False.elim (separate_slots _ _ h.symm)
    · exact second_injective h

end Green53PairedComplements

#print axioms Green53PairedComplements.first_slot
#print axioms Green53PairedComplements.second_slot
#print axioms Green53PairedComplements.first_injective
#print axioms Green53PairedComplements.second_injective
#print axioms Green53PairedComplements.separate_slots
#print axioms Green53PairedComplements.mixed_pairs
#print axioms Green53PairedComplements.mixed_count
