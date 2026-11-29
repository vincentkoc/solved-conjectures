import Mathlib.GroupTheory.Index
import Mathlib.Algebra.Module.ZMod
import Mathlib.Tactic

/-! # The index-two Artin–Schreier image in a finite binary field -/

open scoped Pointwise

namespace Green51ReciprocalLabels

variable {K : Type*} [Field K] [Module (ZMod 2) K]

def artinSchreier (K : Type*) [Field K] [Module (ZMod 2) K] : K →+ K where
  toFun x := x^2+x
  map_zero' := by simp
  map_add' x y := by
    have two : (2:K)=0 := by simpa only [one_add_one_eq_two] using ZModModule.add_self (1:K)
    simp [add_sq,two,add_assoc,add_comm,add_left_comm]

theorem mem_artin_kernel (x : K) : x∈(artinSchreier K).ker ↔ x=0 ∨ x=1 := by
  change x^2+x=0 ↔ _
  rw [show x^2+x=x*(x+1) by ring,mul_eq_zero,add_eq_zero_iff_eq_neg,ZModModule.neg_eq_self]

theorem artin_index [Finite K] : (artinSchreier K).range.index=2 := by
  rw [AddSubgroup.index_range,Nat.card_eq_two_iff]
  let a : (artinSchreier K).ker := 0
  let b : (artinSchreier K).ker := ⟨1,(mem_artin_kernel 1).mpr (Or.inr rfl)⟩
  refine ⟨a,b,fun eq => zero_ne_one (congrArg Subtype.val eq),?_⟩
  apply Set.eq_univ_of_forall
  intro x
  rcases (mem_artin_kernel _).mp x.property with zero|one
  · exact Or.inl (Subtype.ext zero)
  · exact Or.inr (Subtype.ext one)

theorem one_of_three [Finite K] (a b : K) :
    a∈(artinSchreier K).range ∨ b∈(artinSchreier K).range ∨ a+b∈(artinSchreier K).range := by
  by_cases ha : a∈(artinSchreier K).range
  · exact Or.inl ha
  by_cases hb : b∈(artinSchreier K).range
  · exact Or.inr (Or.inl hb)
  exact Or.inr (Or.inr ((AddSubgroup.add_mem_iff_of_index_two artin_index).mpr (iff_of_false ha hb)))

end Green51ReciprocalLabels

#print axioms Green51ReciprocalLabels.artinSchreier
#print axioms Green51ReciprocalLabels.mem_artin_kernel
#print axioms Green51ReciprocalLabels.artin_index
#print axioms Green51ReciprocalLabels.one_of_three
