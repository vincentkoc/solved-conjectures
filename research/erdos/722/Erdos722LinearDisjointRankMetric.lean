import Erdos722CoefficientSpanPencils
import Erdos722PencilOriginDistances

/-! The graph metric from two aligned systems agrees, for each budget,
with the coefficient-space rank in their linearly disjoint compositum. -/
namespace Erdos722.PencilDistances
open CompositumPencils SublinePencils OnePoint Module IntermediateField
open scoped Classical
variable {R K : Type*} [Field R] [Field K] [Algebra R K] [FiniteDimensional R K]
variable [DecidableEq K] [Fintype K] (A B : IntermediateField R K)
variable [Fintype A.toSubfield] [Fintype B.toSubfield]
variable (H : A.LinearDisjoint B) (J : A.toSubalgebra⊔B.toSubalgebra=⊤)
variable {ι : Type*} [Fintype ι] (b : Basis ι R B)

theorem arrival_rank (x u y : K) (hu : u≠0) (n : ℕ) :
    arrival (design A.toSubfield∪design B.toSubfield) ∞ (finiteFrame x u) n (↑y) ↔
      finrank R (coeffSpace A B H J b ((y-x)/u))≤n :=
  (arrival_iff _ _ x u y hu n).trans (rank_iff A B H J b _ n)

theorem shortest_rank (x u y : K) (hu : u≠0) :
    let r := finrank R (coeffSpace A B H J b ((y-x)/u))
    arrival (design A.toSubfield∪design B.toSubfield) ∞ (finiteFrame x u) r (↑y) ∧
      ∀ i<r,¬arrival (design A.toSubfield∪design B.toSubfield) ∞ (finiteFrame x u) i (↑y) :=
  ⟨(arrival_rank A B H J b x u y hu _).mpr le_rfl,
    fun i hi h ↦ hi.not_ge ((arrival_rank A B H J b x u y hu i).mp h)⟩

theorem coprime_rank (cp : (finrank R A).Coprime (finrank R B))
    (x u y : K) (hu : u≠0) (n : ℕ) :
    arrival (design A.toSubfield∪design B.toSubfield) ∞ (finiteFrame x u) n (↑y) ↔
    finrank R (coeffSpace A B (IntermediateField.LinearDisjoint.of_finrank_coprime cp) J b ((y-x)/u))≤n :=
  arrival_rank A B _ J b x u y hu n

end Erdos722.PencilDistances

#print axioms Erdos722.PencilDistances.arrival_rank
#print axioms Erdos722.PencilDistances.shortest_rank
#print axioms Erdos722.PencilDistances.coprime_rank
