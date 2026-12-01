import Erdos478IndexRestrictionWeights
import Mathlib.Tactic.Ring

/-! Composition of two independent subset thinnings, proved by summing
over the possible intermediate subsets containing the final selection. -/
open Finset
namespace Erdos478.SampledRepeats
open IndexRestrictions
variable {α R : Type*} [DecidableEq α] [CommRing R]

theorem intermediate_weight {V A : Finset α} (sub : A⊆V) (x y : R) :
    ∑ J∈supersetsIn V A,subsetWeight V J x (1-x)*subsetWeight J A y (1-y)=
      subsetWeight V A (x*y) (1-x*y) := by
  have term (C : Finset α) (hC : C∈(V\A).powerset) :
      subsetWeight V (A∪C) x (1-x)*subsetWeight (A∪C) A y (1-y)=
      (x*y)^A.card*subsetWeight (V\A) C (x*(1-y)) (1-x) := by
    have dis : Disjoint A C := disjoint_sdiff.mono_right (mem_powerset.mp hC)
    have ac := card_le_card sub
    rw [subsetWeight,subsetWeight,subsetWeight,card_union_of_disjoint dis,card_sdiff_of_subset sub,
      Nat.add_sub_cancel_left,pow_add,mul_pow,mul_pow,Nat.sub_sub]
    ring
  have expand : (∑ J∈supersetsIn V A,subsetWeight V J x (1-x)*subsetWeight J A y (1-y))=
      ∑ C∈(V\A).powerset,(x*y)^A.card*subsetWeight (V\A) C (x*(1-y)) (1-x) := by
    apply sum_bij' (fun J _ ↦ J\A) (fun C _ ↦ A∪C)
    · intro J h
      exact mem_powerset.mpr (sdiff_subset_sdiff_left A (mem_powerset.mp (mem_filter.mp h).1))
    · intro C h
      exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset sub ((mem_powerset.mp h).trans sdiff_subset)),subset_union_left⟩
    · intro J h
      exact union_sdiff_of_subset (mem_filter.mp h).2
    · intro C h
      have dis : Disjoint A C := disjoint_sdiff.mono_right (mem_powerset.mp h)
      ext i
      simp only [mem_sdiff,mem_union]
      exact ⟨fun hi ↦ hi.1.resolve_left hi.2,fun hi ↦ ⟨Or.inr hi,fun ha ↦ disjoint_left.mp dis ha hi⟩⟩
    · intro J h
      have subJ := (mem_filter.mp h).2
      have fit := mem_powerset.mpr (sdiff_subset_sdiff_left A (mem_powerset.mp (mem_filter.mp h).1))
      simpa only [union_sdiff_of_subset subJ] using term (J\A) fit
  rw [expand,←mul_sum]
  unfold subsetWeight
  rw [sum_pow_mul_eq_add_pow,card_sdiff_of_subset sub]
  congr 2
  ring

end Erdos478.SampledRepeats

#print axioms Erdos478.SampledRepeats.intermediate_weight
