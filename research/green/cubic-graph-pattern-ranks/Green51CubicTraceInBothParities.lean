import Green51AdditiveCubicGraphRows

/-! # binary cubic rows in even and odd extension degree -/

open scoped Pointwise

open Green51FibreBalance Green51CubicOmissions Green51TwistedGraphs

namespace Green51CubicRelationRanks

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

theorem scaled_row (u : K) (L : K →+ K) (z h x : K) :
    shear u L z (h*x)+shear u L z (h*x+h)=u*h^3*(x^2+x+1)+L h := by
  rw [shear_difference,derivative]
  ring

theorem parity_trace (u : K) (L : K →+ K) (z h y : K) (nu : u≠0) (nh : h≠0) :
    (∃ x,shear u L z x+shear u L z (x+h)=y) ↔
      Algebra.trace F K ((y+L h)/(u*h^3))=Algebra.trace F K 1 := by
  let w := (y+L h)/(u*h^3)
  have mult : u*h^3≠0 := mul_ne_zero nu (pow_ne_zero _ nh)
  have solve (s : K) : u*h^3*(s+1)+L h=y ↔ s=w+1 := by
    have flip (a b t : K) : a+t=b ↔ a=b+t := by
      constructor <;> rintro eq
      · rw [←eq,add_assoc,CharTwo.add_self_eq_zero,add_zero]
      · rw [eq,add_assoc,CharTwo.add_self_eq_zero,add_zero]
    rw [flip,mul_comm (u*h^3),←eq_div_iff mult]
    exact flip s w 1
  have eq : (∃ x,shear u L z x+shear u L z (x+h)=y) ↔ ∃ v : K,v^2+v=w+1 := by
    constructor
    · rintro ⟨x,hx⟩
      refine ⟨x/h,(solve _).mp ?_⟩
      rw [←scaled_row,show h*(x/h)=x by field_simp]
      exact hx
    · rintro ⟨v,hv⟩
      exact ⟨h*v,(scaled_row u L z h v).trans ((solve _).mpr hv)⟩
  rw [eq,←(Green51GoldForms.absolute_trace_test.2 (w+1)),map_add]
  change Algebra.trace F K w+Algebra.trace F K 1=0 ↔ _
  exact (by decide : ∀ a b : F,a+b=0 ↔ a=b) _ _

end Green51CubicRelationRanks

#print axioms Green51CubicRelationRanks.scaled_row
#print axioms Green51CubicRelationRanks.parity_trace
