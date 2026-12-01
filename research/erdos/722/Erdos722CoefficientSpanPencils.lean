import Erdos722TensorRankCertificates

/-! A basis of the span of the coefficients supplies a shortest product
decomposition. Its right factors are reconstructed from their coordinates. -/
namespace Erdos722.PencilDistances
open Module Submodule IntermediateField
open scoped BigOperators
variable {R K : Type*} [Field R] [Field K] [Algebra R K] [FiniteDimensional R K]
variable (A B : IntermediateField R K) (H : A.LinearDisjoint B)
variable (J : A.toSubalgebra⊔B.toSubalgebra=⊤) {ι : Type*} [Fintype ι] (b : Basis ι R B)

theorem rank_upper (z : K) : ProductSum A.toSubfield B.toSubfield (finrank R (coeffSpace A B H J b z)) z := by
  classical
  let c := H.basisOfBasisRight J b
  let U := coeffSpace A B H J b z
  let l := Module.finBasis R U
  let v (i : ι) : U := ⟨c.repr z i,subset_span ⟨i,rfl⟩⟩
  let a (j : Fin (finrank R U)) : A := l j
  let y (j : Fin (finrank R U)) : B := b.equivFun.symm (fun i ↦ l.repr (v i) j)
  have coords (j : Fin (finrank R U)) (i : ι) : b.repr (y j) i=l.repr (v i) j :=
    congrFun (b.equivFun.apply_symm_apply _) i
  have rep : (∑ j,(a j:K)*(y j:K))=z := by
    apply c.repr.injective
    apply Finsupp.ext
    intro i
    rw [show c.repr (∑ j,(a j:K)*(y j:K)) i=_ from coeff_sum A B H J b _ a y i]
    simp_rw [coords]
    simpa only [Submodule.coe_sum,SetLike.val_smul] using congrArg (fun t : U ↦ (t:A)) (l.sum_repr (v i))
  simpa only [rep] using sum_to_products A.toSubfield B.toSubfield _ a y

theorem rank_iff (z : K) (n : ℕ) :
    ProductSum A.toSubfield B.toSubfield n z ↔ finrank R (coeffSpace A B H J b z)≤n :=
  ⟨rank_lower A B H J b n z,products_mono _ _ (rank_upper A B H J b z)⟩

end Erdos722.PencilDistances

#print axioms Erdos722.PencilDistances.rank_upper
#print axioms Erdos722.PencilDistances.rank_iff
