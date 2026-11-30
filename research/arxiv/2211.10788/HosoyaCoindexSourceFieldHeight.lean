import HosoyaCoindexSourceFieldDegree
import HosoyaCoindexPairFieldHeight

/-! The concrete odd Fibonacci source splitting field has logarithmic root discriminant. -/
namespace Arxiv.«2211.10788».CoindexDiscriminants
open Polynomial DicksonModels DicksonDivisors OddHosoyaAction IntermediateField
noncomputable section

variable {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] {n : ℕ} [NeZero n] (L : Layer K n)

def sourceCoordinate (i : ZMod n) : sourcePair L := ⟨L.node false i,node_mem_source_pair L i⟩

theorem source_coordinate_equation (i : ZMod n) : D n (sourceCoordinate L i)= -3 := by
  apply (sourcePair L).val.injective
  change (sourcePair L).val.toRingHom (D n (sourceCoordinate L i))=(sourcePair L).val.toRingHom (-3)
  rw [map_D,map_neg,_root_.map_ofNat]
  change D n (L.node false i)= -3
  simpa only [model,Bool.false_eq_true,if_false,IsRoot.def,eval_sub,eval_C,sub_eq_zero,D]
    using L.node_root false i

theorem coordinate_pair_generates :
    Algebra.adjoin ℚ ({sourceCoordinate L 0,sourceCoordinate L 1}:Set (sourcePair L))=⊤ := by
  have eqA : (DivisionRing.toRatAlgebra : Algebra ℚ (sourcePair L))=(sourcePair L).algebra' := Subsingleton.elim _ _
  rw [eqA]
  letI : Algebra ℚ (sourcePair L) := (sourcePair L).algebra'
  apply (IntermediateField.adjoin_eq_top_iff).mp
  let S : Set (sourcePair L) := {sourceCoordinate L 0,sourceCoordinate L 1}
  have lifted : IntermediateField.lift (IntermediateField.adjoin ℚ S)=sourcePair L := by
    rw [IntermediateField.lift_adjoin]
    apply congrArg (IntermediateField.adjoin ℚ)
    ext x
    constructor
    · rintro ⟨v,m,rfl⟩
      rcases Set.mem_insert_iff.mp m with rfl|m
      · exact Set.mem_insert _ _
      · rw [Set.mem_singleton_iff.mp m]
        exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    · intro m
      rcases Set.mem_insert_iff.mp m with rfl|m
      · exact ⟨sourceCoordinate L 0,Set.mem_insert _ _,rfl⟩
      · rw [Set.mem_singleton_iff.mp m]
        exact ⟨sourceCoordinate L 1,Set.mem_insert_of_mem _ (Set.mem_singleton _),rfl⟩
  apply top_unique
  intro x _
  apply (IntermediateField.mem_lift x).mp
  rw [lifted]
  exact x.property

theorem source_field_log_discriminant (large : 1<n) (odd : Odd n) :
    let N:=n*Nat.totient n
    Real.log |(NumberField.discr (sourcePair L) : ℝ)| / (N:ℝ) ≤ 2*Real.log ((N:ℝ)*64) := by
  have bound := (pair_field_degree_height large (source_coordinate_equation L 0)
    (source_coordinate_equation L 1) (coordinate_pair_generates L)).2
  simpa only [source_pair_degree L odd] using bound

#print axioms coordinate_pair_generates
#print axioms source_field_log_discriminant
end
end Arxiv.«2211.10788».CoindexDiscriminants
