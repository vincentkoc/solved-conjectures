import CunninghamJonesEisensteinUnitFibre
/-! One conjugate evaluation determines every polynomial of degree below the Jones fibre degree. -/
namespace CunninghamChain.JonesUnitEquations
open Polynomial IntermediateField Module
open scoped Polynomial IntermediateField

noncomputable section
variable {K : Type*} [Field K] [CharZero K] [Algebra ℚ K] [FiniteDimensional ℚ K]

theorem conjugate_degree {j : ℕ} (hj : 0<j) {z : K}
    (hz : aeval z ((fibre j).map (Int.castRingHom ℚ))=0) :
    (minpoly ℚ (2/z)).natDegree=j := by
  obtain ⟨deg,mon⟩:=fibre_shape j
  have eq:=minpoly.eq_of_irreducible_of_monic (fibre_irreducible j hj) hz (mon.map _)
  have m : (minpoly ℚ z).natDegree=j := by rw [←eq,mon.natDegree_map,deg]
  have sub : ℚ⟮(2/z)⟯=ℚ⟮z⟯ := by
    apply le_antisymm
    · apply adjoin_simple_le_iff.mpr
      exact div_mem (by simpa using (IntermediateField.natCast_mem ℚ⟮z⟯ 2)) (mem_adjoin_simple_self ℚ z)
    · apply adjoin_simple_le_iff.mpr
      have e : (2:K)/(2/z)=z := by by_cases zz : z=0 <;> field_simp [zz]
      have h : (2:K)/(2/z)∈ℚ⟮(2/z)⟯ := div_mem
        (by simpa using IntermediateField.natCast_mem ℚ⟮(2/z)⟯ 2) (mem_adjoin_simple_self ℚ _)
      simpa only [e] using h
  rw [←adjoin.finrank (IsIntegral.of_finite ℚ (2/z)),sub,
    adjoin.finrank (IsIntegral.of_finite ℚ z),m]

theorem recover_factor {j : ℕ} (hj : 0<j) {z : K}
    (hz : aeval z ((fibre j).map (Int.castRingHom ℚ))=0)
    {A B : ℚ[X]} (a : A.natDegree<j) (b : B.natDegree<j)
    (eq : aeval (2/z) A=aeval (2/z) B) : A=B := by
  by_contra ne
  have dvd:=minpoly.dvd ℚ (2/z) (show aeval (2/z) (A-B)=0 by rw [map_sub,eq,sub_self])
  have l:=natDegree_le_of_dvd dvd (sub_ne_zero.mpr ne)
  have u:=(natDegree_sub_le A B).trans_lt (max_lt a b)
  rw [conjugate_degree hj hz] at l
  omega

#print axioms recover_factor
end
end CunninghamChain.JonesUnitEquations
