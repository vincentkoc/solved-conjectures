import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-! A proper subset of a fully symmetric family cannot have zero sum unless all values coincide. -/
namespace CunninghamChain.JonesEvenTrace
open Finset Polynomial
variable {I L : Type*} [Field L]

theorem equal_across {s : Finset I} {v : I → L} {a b : I}
    (inside : a ∈ s) (outside : b ∉ s) (zero : ∑ i ∈ s, v i=0)
    (permute : ∀ π : Equiv.Perm I, ∃ g : L ≃+* L, ∀ i, g (v i)=v (π i)) :
    v a=v b := by
  classical
  obtain ⟨g,action⟩:=permute (Equiv.swap a b)
  have transported := congrArg g zero
  simp only [map_sum, map_zero, action] at transported
  have rest : ∑ i ∈ s.erase a, v ((Equiv.swap a b) i)=∑ i ∈ s.erase a, v i := by
    apply sum_congr rfl
    intro i hi
    obtain ⟨ia,is⟩:=mem_erase.mp hi
    have ib : i≠b := by rintro rfl;exact outside is
    rw [Equiv.swap_apply_of_ne_of_ne ia ib]
  rw [←s.sum_erase_add _ inside] at zero transported
  rw [rest,Equiv.swap_apply_left] at transported
  exact add_left_cancel (zero.trans transported.symm)

theorem proper_sum_ne_zero {s : Finset I} {v : I → L}
    (nonempty : s.Nonempty) (proper : ∃ b, b ∉ s) (different : ∃ i j, v i≠v j)
    (permute : ∀ π : Equiv.Perm I, ∃ g : L ≃+* L, ∀ i, g (v i)=v (π i)) :
    ∑ i ∈ s, v i≠0 := by
  classical
  intro zero
  obtain ⟨a,ha⟩:=nonempty
  obtain ⟨b,hb⟩:=proper
  have cross := fun {i j} (hi : i∈s) (hj : j∉s) => equal_across hi hj zero permute
  have constant (i : I) : v i=v a := by
    by_cases hi : i∈s
    · exact (cross hi hb).trans (cross ha hb).symm
    · exact (cross ha hi).symm
  obtain ⟨i,j,ne⟩:=different
  exact ne ((constant i).trans (constant j).symm)

#print axioms proper_sum_ne_zero
end CunninghamChain.JonesEvenTrace
