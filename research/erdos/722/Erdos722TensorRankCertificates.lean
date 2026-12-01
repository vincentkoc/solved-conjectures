import Erdos722ProductLengthCoordinates

/-! Relative to a basis of the second subfield extended to the compositum,
the coefficients of a sum of n products lie in the span of its n left factors. -/
namespace Erdos722.PencilDistances
open Module Submodule IntermediateField
open scoped BigOperators
variable {R K : Type*} [Field R] [Field K] [Algebra R K]
variable (A B : IntermediateField R K) (H : A.LinearDisjoint B)
variable (J : A.toSubalgebra⊔B.toSubalgebra=⊤) {ι : Type*} (b : Basis ι R B)

noncomputable def coeffSpace (z : K) : Submodule R A :=
  span R (Set.range fun i ↦ (H.basisOfBasisRight J b).repr z i)

theorem product_coeff (a : A) (y : B) (i : ι) :
    (H.basisOfBasisRight J b).repr ((a:K)*(y:K)) i=(b.repr y i) • a := by
  let c := H.basisOfBasisRight J b
  have eq : c.repr (y:K) i=algebraMap R A (b.repr y i) := by
    apply (algebraMap A K).injective
    rw [←IsScalarTower.algebraMap_apply R A K]
    exact H.algebraMap_basisOfBasisRight_repr_apply J b y i
  change c.repr (a • (y:K)) i=_
  rw [map_smul,Finsupp.smul_apply,eq]
  change a*algebraMap R A (b.repr y i)=(b.repr y i) • a
  rw [Algebra.smul_def (b.repr y i) a]
  exact mul_comm a (algebraMap R A (b.repr y i))

theorem coeff_sum (n : ℕ) (a : Fin n → A) (v : Fin n → B) (i : ι) :
    (H.basisOfBasisRight J b).repr (∑ j,(a j:K)*(v j:K)) i=∑ j,(b.repr (v j) i) • a j := by
  simp only [map_sum,Finsupp.finsetSum_apply,product_coeff A B H J b]

theorem rank_lower [FiniteDimensional R K] (n : ℕ) (z : K)
    (h : ProductSum A.toSubfield B.toSubfield n z) : finrank R (coeffSpace A B H J b z)≤n := by
  classical
  obtain ⟨a,v,rfl⟩ := (show ∃ a : Fin n → A,∃ v : Fin n → B,z=∑ i,(a i:K)*(v i:K) from products_to_sum _ _ h)
  let U : Submodule R A := span R (Set.range a)
  have incl : coeffSpace A B H J b (∑ j,(a j:K)*(v j:K))≤U := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    change (H.basisOfBasisRight J b).repr (∑ j,(a j:K)*(v j:K)) i ∈ U
    rw [coeff_sum A B H J b n a v i]
    exact U.sum_mem fun j _ ↦ U.smul_mem _ (subset_span ⟨j,rfl⟩)
  exact (Submodule.finrank_mono incl).trans (by simpa [U,Set.finrank] using (finrank_range_le_card (R:=R) a))

end Erdos722.PencilDistances

#print axioms Erdos722.PencilDistances.coeffSpace
#print axioms Erdos722.PencilDistances.product_coeff
#print axioms Erdos722.PencilDistances.coeff_sum
#print axioms Erdos722.PencilDistances.rank_lower
