import Green53UnpairedShiftSites

/-! # Recovering each fixed coordinate outside the free pairs -/

open scoped Pointwise

open Finset Green53BasisHoles Green53PairedComplements
namespace Green53ExactMedianCaps
open scoped Classical

theorem shear_even_at {n : ℕ} (x : Cube n) (j : Fin n) (hj : j.val%2≠1) :
    pair_shear n x j=x j := by
  change (if j.val%2=1 then (_ : Cube n →ₗ[ZMod 2] ZMod 2) else _) x = _
  rw [if_neg hj]
  rfl

theorem pin_recovery {n : ℕ} (x v y : Cube n)
    (pin : ∀ j∈remainder_sites y, pair_shear n x j=pair_shear n v j) :
    ∀ j∈remainder_sites y,x j=v j := by
  intro j hj
  by_cases odd : j.val%2=1
  · let k : Fin (n/2) := ⟨j.val/2,by omega⟩
    have eqn : second_slot k=j := by apply Fin.ext; dsimp [second_slot,k]; omega
    have left : first_slot k ∈ remainder_sites y := by
      apply mem_compl.mpr
      intro h
      rcases mem_union.mp h with h|h
      · obtain ⟨l,hl,e⟩ := mem_image.mp h
        have ke := first_injective e
        apply (mem_compl.mp hj)
        exact mem_union_right _ (mem_image.mpr ⟨l,hl,ke ▸ eqn⟩)
      · obtain ⟨l,_,e⟩ := mem_image.mp h
        exact separate_slots _ _ e.symm
    have a := pin (first_slot k) left
    have b := pin j hj
    rw [←eqn,shear_second,shear_second] at b
    simp only [shear_first] at a
    rw [a] at b
    simpa [eqn] using add_right_cancel b
  · have b := pin j hj
    simpa only [shear_even_at _ _ odd] using b

end Green53ExactMedianCaps

#print axioms Green53ExactMedianCaps.shear_even_at
#print axioms Green53ExactMedianCaps.pin_recovery
