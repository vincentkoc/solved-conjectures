import CunninghamJonesFactorParameterRecovery
/-! Rational reducibility at positive degree is witnessed by a monic integral factor of at most half the degree. -/
namespace CunninghamChain.JonesUnitEquations
open Polynomial Finset
open scoped Polynomial
noncomputable section

theorem short_split {j m : ℕ} (hj : 0<j) :
    ¬Irreducible ((jonesSumPolynomial m j).map (Int.castRingHom ℚ)) ↔
    ∃ A B : ℤ[X],A.Monic ∧ B.Monic ∧ A*B=jonesSumPolynomial m j ∧
      0<A.natDegree ∧ A.natDegree≤j/2 := by
  obtain ⟨deg,mon⟩:=jonesSumPolynomial_shape m j
  have hm:=mon hj
  have ne : jonesSumPolynomial m j≠1 := by
    intro eq
    rw [eq,natDegree_one] at deg
    omega
  rw [←IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive,
    hm.irreducible_iff_natDegree',and_iff_right ne,deg]
  simp only [Finset.mem_Ioc]
  constructor
  · intro h
    push Not at h
    obtain ⟨B,A,hb,ha,e,d⟩:=h
    exact ⟨A,B,ha,hb,mul_comm A B ▸ e,d.1,d.2⟩
  · rintro ⟨A,B,ha,hb,e,pa,da⟩ h
    exact h B A hb ha ((mul_comm B A).trans e) ⟨pa,da⟩

#print axioms short_split
end
end CunninghamChain.JonesUnitEquations
