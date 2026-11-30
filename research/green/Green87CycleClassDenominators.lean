import Mathlib.GroupTheory.Perm.Centralizer
import Mathlib

/-! When a previously absent cycle length is included, its whole factorial
and power contribution separates from the cycle-class denominator. -/

namespace Green87CycleClassDenominators

open Finset Multiset

def denom (m : Multiset ℕ) : ℕ := m.prod * ∏ t ∈ m.toFinset, (m.count t).factorial

theorem enlarge (m : Multiset ℕ) (S : Finset ℕ) (h : m.toFinset ⊆ S) :
    denom m=m.prod * ∏ t ∈ S, (m.count t).factorial := by
  unfold denom
  congr 1
  exact prod_subset h (fun t _ ht => by simp_all [Multiset.count_eq_zero_of_notMem])

theorem adjoin {m : Multiset ℕ} {j : ℕ} (absent : j ∉ m) (c : ℕ) :
    denom (m + replicate c j)=denom m * (j^c * c.factorial) := by
  classical
  have sub : (m+replicate c j).toFinset ⊆ insert j m.toFinset := by
    intro t ht
    rcases Multiset.mem_add.mp (Multiset.mem_toFinset.mp ht) with h|h
    · exact mem_insert_of_mem (Multiset.mem_toFinset.mpr h)
    · exact (Multiset.eq_of_mem_replicate h) ▸ mem_insert_self _ _
  rw [enlarge _ _ sub,prod_insert (by simpa using absent),Multiset.count_add,
    Multiset.count_eq_zero_of_notMem absent,Multiset.count_replicate_self,zero_add]
  have rest : (∏ t ∈ m.toFinset, ((m+replicate c j).count t).factorial) =
      ∏ t ∈ m.toFinset, (m.count t).factorial := by
    apply prod_congr rfl
    intro t ht
    have ne : t ≠ j := fun eq => absent (eq ▸ Multiset.mem_toFinset.mp ht)
    simp [Multiset.count_add,Multiset.count_replicate,ne,Ne.symm ne]
  rw [rest,Multiset.prod_add,Multiset.prod_replicate,denom]
  ring

theorem positive {m : Multiset ℕ} (pos : ∀ j ∈ m, 0 < j) : 0 < denom m := by
  apply Nat.mul_pos
  · exact Multiset.prod_pos pos
  · exact Finset.prod_pos (fun _ _ => Nat.factorial_pos _)

end Green87CycleClassDenominators

#print axioms Green87CycleClassDenominators.denom
#print axioms Green87CycleClassDenominators.enlarge
#print axioms Green87CycleClassDenominators.adjoin
#print axioms Green87CycleClassDenominators.positive
