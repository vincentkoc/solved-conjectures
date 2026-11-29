import Erdos722SteinerTraceFlags
import Mathlib.Tactic

/-! A face contained in one block of a pair design meets every other block
in at most one point. Each singleton trace has an exact flag count. -/
namespace Erdos722.CyclicPacking
open Finset SubsystemPacking
open scoped Classical
noncomputable section

theorem external_face_trace_le_one {v k : ℕ} {D : Finset (Finset (Fin v))}
    (design : D.IsBlockDesign 2 k) {A B U : Finset (Fin v)} (ha : A∈D) (hb : B∈D)
    (different : B≠A) (sub : U⊆A) : (B∩U).card≤1 := by
  by_contra! many
  obtain ⟨S,inside,sz⟩ := exists_subset_card_eq (show 2≤(B∩U).card by omega)
  exact different ((design.2 S sz).unique ⟨hb,inside.trans inter_subset_left⟩
    ⟨ha,(inside.trans inter_subset_right).trans sub⟩)

theorem singleton_face_flag_count {v : ℕ} {D : Finset (Finset (Fin v))}
    (design : D.IsBlockDesign 2 5) {A U : Finset (Fin v)} (ha : A∈D)
    (sub : U⊆A) (large : 2≤U.card) {x : Fin v} (hx : x∈U) :
    4*((traceFibre D U {x}).card+1)=v-1 := by
  have mainTrace : A∩U=U := inter_eq_right.mpr sub
  have notSingle : A∉traceFibre D U {x} := by
    intro h
    have eq := (mem_filter.mp h).2
    rw [mainTrace] at eq
    have c := congrArg card eq
    simp only [card_singleton] at c
    omega
  have classes : insert A (traceFibre D U {x})=D.filter ({x}⊆·) := by
    ext B
    constructor
    · intro h
      rcases mem_insert.mp h with rfl|h
      · exact mem_filter.mpr ⟨ha,singleton_subset_iff.mpr (sub hx)⟩
      · exact mem_filter.mpr (fibre_contains h)
    · intro h
      obtain ⟨hb,flag⟩ := mem_filter.mp h
      by_cases eq : B=A
      · exact mem_insert.mpr (Or.inl eq)
      · have inc : {x}⊆B∩U := singleton_subset_iff.mpr (mem_inter.mpr ⟨singleton_subset_iff.mp flag,hx⟩)
        have le := external_face_trace_le_one design ha hb eq sub
        have tr : B∩U={x} := (eq_of_subset_of_card_le inc (by simpa only [card_singleton] using le)).symm
        exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨hb,tr⟩))
  have flags := IntegralDesign.flag_count design ({x} : Finset (Fin v)) (by simp)
  rw [←classes,card_insert_of_notMem notSingle] at flags
  simpa using flags

#print axioms external_face_trace_le_one
#print axioms singleton_face_flag_count
end
end Erdos722.CyclicPacking
