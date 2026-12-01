import Erdos722ThreeCommonDirections

/-! The second root of the minimal quadratic polynomial is another
scalar basis vector, including in characteristic two. -/
namespace Erdos722.QuadraticCircleRigidity
open TransversalGrids SublinePencils
variable {K : Type*} [Field K] [Fintype K] (E : Subfield K) [Fintype E]

theorem quadratic_coordinates (square : Fintype.card K=Fintype.card E*Fintype.card E)
    {a : K} (out : a∉E) : ∀ x : K,∃ u v : E,x=(u:K)+(v:K)*a := by
  have ind : a∉axis E 0 1 := by
    rintro ⟨i,h⟩
    exact out ((show a=(i:K) by simpa using h) ▸ i.2)
  intro x
  obtain ⟨⟨u,v⟩,eq⟩ := (scalar_square_basis E square 0 1 a one_ne_zero ind).2 x
  exact ⟨u,v,by simpa only [point,zero_add,mul_one] using eq.symm⟩

theorem conjugate_coordinate (square : Fintype.card K=Fintype.card E*Fintype.card E)
    {z : K} (outside : z∉E) :
    ∃ (a : K) (t n : E),a∉E ∧ z=(t:K)-a ∧ a^2=(t:K)*a-(n:K) ∧
      ∀ x : K,∃ u v : E,x=(u:K)+(v:K)*a := by
  obtain ⟨w,t,eq⟩ := quadratic_coordinates E square outside (z^2)
  let a := (t:K)-z
  have conj : z=(t:K)-a := by dsimp [a]; ring
  have out : a∉E := fun h ↦ outside (conj ▸ E.sub_mem t.2 h)
  refine ⟨a,t,-w,out,conj,?_,quadratic_coordinates E square out⟩
  dsimp [a]
  linear_combination eq

end Erdos722.QuadraticCircleRigidity

#print axioms Erdos722.QuadraticCircleRigidity.quadratic_coordinates
#print axioms Erdos722.QuadraticCircleRigidity.conjugate_coordinate
