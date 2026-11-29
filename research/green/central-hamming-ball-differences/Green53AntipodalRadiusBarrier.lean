import Green53FixedShiftWitnesses

/-! # The antipodal obstruction at the next integer radius -/

open scoped Pointwise

open Finset Green53BasisHoles
namespace Green53PairedComplements
open scoped Classical

theorem antipodal_distances {n : ℕ} (x c : Cube n) :
    hammingDist x c + hammingDist (x+1) c = n := by
  classical
  have same : (univ.filter fun j : Fin n => (x+1) j≠c j) = univ.filter fun j => ¬(x j≠c j) := by
    ext j
    simp only [mem_filter,mem_univ,true_and]
    exact (show ∀ a b : ZMod 2, a+1≠b ↔ ¬(a≠b) from by decide) _ _
  simpa only [hammingDist,same,card_univ,Fintype.card_fin] using
    (show (univ.filter fun j => x j≠c j).card+(univ.filter fun j => (x+1) j≠c j).card =
        (univ : Finset (Fin n)).card by rw [same,card_filter_add_card_filter_not])

theorem no_antipodal_pair {K n : ℕ} (b : Fin K → Frame n) (i : Fin K)
    (c : Fin K → Cube n) (R : ℕ) (large : n/2≤R) :
    witnesses b c ((b i).symm 1) R = ∅ := by
  classical
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨lo,hi⟩ := (mem_filter.mp hx).2 i
  rw [map_add,LinearEquiv.apply_symm_apply] at hi
  have both := antipodal_distances (b i x) (c i)
  omega

end Green53PairedComplements

#print axioms Green53PairedComplements.antipodal_distances
#print axioms Green53PairedComplements.no_antipodal_pair
