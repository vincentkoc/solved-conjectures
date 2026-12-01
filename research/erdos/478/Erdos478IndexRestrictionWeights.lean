import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum

/-! For every fixed set of marked indices, sum the retention weights of
all index subsets that contain it. The two weights are unnormalized. -/
namespace Erdos478.IndexRestrictions
open Finset
variable {α R : Type*} [DecidableEq α] [CommSemiring R]

def supersetsIn (V B : Finset α) := V.powerset.filter fun J ↦ B⊆J

def subsetWeight (V J : Finset α) (u v : R) := u^J.card*v^(V.card-J.card)

theorem supersets_weight {V B : Finset α} (sub : B⊆V) (u v : R) :
    ∑ J∈supersetsIn V B,subsetWeight V J u v=u^B.card*(u+v)^(V.card-B.card) := by
  rw [←card_sdiff_of_subset sub,←sum_pow_mul_eq_add_pow u v (V\B),mul_sum]
  apply sum_bij' (fun J _ ↦ J\B) (fun C _ ↦ B∪C)
  · intro J hJ
    exact mem_powerset.mpr (sdiff_subset_sdiff_left B (mem_powerset.mp (mem_filter.mp hJ).1))
  · intro C hC
    have hs := mem_powerset.mp hC
    exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset sub (hs.trans sdiff_subset)),subset_union_left⟩
  · intro J hJ
    exact union_sdiff_of_subset (mem_filter.mp hJ).2
  · intro C hC
    have dis : Disjoint B C := disjoint_sdiff.mono_right (mem_powerset.mp hC)
    ext i
    simp only [mem_sdiff,mem_union]
    exact ⟨fun h ↦ h.1.resolve_left h.2,fun hi ↦ ⟨Or.inr hi,fun hb ↦ disjoint_left.mp dis hb hi⟩⟩
  · intro J hJ
    have bs := (mem_filter.mp hJ).2
    have js := mem_powerset.mp (mem_filter.mp hJ).1
    have bj := card_le_card bs
    have jv := card_le_card js
    rw [card_sdiff_of_subset bs,card_sdiff_of_subset sub]
    unfold subsetWeight
    rw [←mul_assoc,←pow_add,show B.card+(J.card-B.card)=J.card by omega,
      show V.card-B.card-(J.card-B.card)=V.card-J.card by omega]

#print axioms supersetsIn
#print axioms subsetWeight
#print axioms supersets_weight
end Erdos478.IndexRestrictions
