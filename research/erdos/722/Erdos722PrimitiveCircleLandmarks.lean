import Erdos722SourceFrameMultiplicity
import Erdos722FramedCircleData

/-! One extra primitive coordinate determines every full embedding once
three ordered images are fixed, even for a strict target extension. -/
namespace Erdos722.CircleInterpolation
open Matrix OnePoint Finset SublinePencils SublineEmbeddings ScalarGraphTests
open scoped Classical
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L]

omit [DecidableEq K] in
theorem primitive_coordinate (large : 2<Fintype.card K) :
    ∃ z : K,z≠0 ∧ z≠1 ∧ ∀ x : K,x≠0 → ∃ n : ℕ,z^n=x := by
  obtain ⟨z,hz,gen⟩ := primitive_scalar (S:=K)
  obtain ⟨c,hc,other⟩ := third_of_card large (0:K) 1
  refine ⟨z,hz,?_,gen⟩
  intro one
  obtain ⟨n,eq⟩ := gen c hc
  exact other (by simpa only [one,one_pow] using eq.symm)

noncomputable def fourthPoint (h : Fin 3 ↪ OnePoint K) (z : K) : OnePoint K := frameChart h • (↑z : OnePoint K)

omit [Fintype K] in
theorem fourth_outside (h : Fin 3 ↪ OnePoint K) {z : K} (nz : z≠0) (no : z≠1) :
    fourthPoint h z∉univ.map h := by
  intro bad
  obtain ⟨i,_,eq⟩ := mem_map.mp bad
  rw [←frameChart_apply h i] at eq
  have clash : standardFrame K i=(↑z : OnePoint K) := MulAction.injective (frameChart h) eq
  fin_cases i
  · exact OnePoint.infty_ne_coe z clash
  · exact nz (coe_eq_coe.mp clash).symm
  · exact no (coe_eq_coe.mp clash).symm

variable (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F]

theorem primitive_separates (ep : E≠⊤) (ec : 2<Fintype.card E) (h : Fin 3 ↪ OnePoint K)
    {z : K} (gen : ∀ x : K,x≠0 → ∃ n : ℕ,z^n=x) {u v : OnePoint K ↪ OnePoint L}
    (hu : u∈fullMaps E F) (hv : v∈fullMaps E F) (agree : ∀ i,u (h i)=v (h i))
    (extra : u (fourthPoint h z)=v (fourthPoint h z)) : u=v := by
  let a := frameChart h
  let b := frameChart (h.trans u)
  have uf : fitsFrame a b u := fun i ↦ by change u (frameChart h • _)=frameChart (h.trans u) • _;rw [frameChart_apply,frameChart_apply];rfl
  have vf : fitsFrame a b v := fun i ↦ by change v (frameChart h • _)=frameChart (h.trans u) • _;rw [frameChart_apply,frameChart_apply,←agree i];rfl
  obtain ⟨_,f,ef⟩ := full_frame_classification E F ep ec a b (mem_filter.mp hu).2 uf
  obtain ⟨_,g,eg⟩ := full_frame_classification E F ep ec a b (mem_filter.mp hv).2 vf
  change u (a • (↑z : OnePoint K))=v (a • (↑z : OnePoint K)) at extra
  rw [ef,eg,charted_at,charted_at] at extra
  have atz : f z=g z := coe_eq_coe.mp (MulAction.injective b extra)
  have same : f=g := by
    ext x
    by_cases zero : x=0
    · simp [zero]
    obtain ⟨n,rfl⟩ := gen x zero
    rw [map_pow,map_pow,atz]
  rw [ef,eg,same]

theorem separating_four (ep : E≠⊤) (ec : 2<Fintype.card E) (h : Fin 3 ↪ OnePoint K) :
    ∃ x∉univ.map h,∀ u∈fullMaps E F,∀ v∈fullMaps E F,
      (∀ i,u (h i)=v (h i)) → u x=v x → u=v := by
  have size := Fintype.card_le_of_injective (E.subtype : E → K) E.subtype.injective
  obtain ⟨z,nz,no,gen⟩ := primitive_coordinate (lt_of_lt_of_le ec size)
  exact ⟨fourthPoint h z,fourth_outside h nz no,fun _ hu _ hv ↦ primitive_separates E F ep ec h gen hu hv⟩

end Erdos722.CircleInterpolation

#print axioms Erdos722.CircleInterpolation.primitive_coordinate
#print axioms Erdos722.CircleInterpolation.fourthPoint
#print axioms Erdos722.CircleInterpolation.fourth_outside
#print axioms Erdos722.CircleInterpolation.primitive_separates
#print axioms Erdos722.CircleInterpolation.separating_four
