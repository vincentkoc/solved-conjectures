import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The attainable total numbers of moved points in independent permutations. -/

namespace Erdos478.DiscriminantCharacters
open Finset

theorem split_displacement {a b n : ℕ} (ha : 3≤a) (hb : 3≤b) (hn : n≤a+b) (one : n≠1) :
    ∃ u v : ℕ,u≤a ∧ u≠1 ∧ v≤b ∧ v≠1 ∧ u+v=n := by
  by_cases small : n≤a
  · exact ⟨n,0,small,one,Nat.zero_le _,by decide,by omega⟩
  by_cases edge : n=a+1
  · exact ⟨a-1,2,by omega,by omega,by omega,by decide,by omega⟩
  exact ⟨a,n-a,le_rfl,by omega,by omega,by omega,by omega⟩

theorem distribute_displacement {I : Type*} (cap : I → ℕ) (big : ∀ i, 3≤cap i)
    (s : Finset I) (n : ℕ) (bound : n≤∑ i∈s,cap i) (one : n≠1) :
    ∃ f : I → ℕ,(∀ i∈s, f i≤cap i ∧ f i≠1) ∧ ∑ i∈s,f i=n := by
  classical
  induction s using Finset.induction_on generalizing n with
  | empty =>
    have hn : n=0 := by simpa using bound
    exact ⟨fun _ ↦ 0,by simp,by simp [hn]⟩
  | @insert i s hi ih =>
    rw [sum_insert hi] at bound
    by_cases empty : s=∅
    · subst s
      have small : n≤cap i := by simpa using bound
      exact ⟨fun _ ↦ n,by simpa using And.intro small one,by simp⟩
    obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr empty
    have enough : 3≤∑ j∈s,cap j :=
      (big j).trans (single_le_sum (fun x _ ↦ Nat.zero_le (cap x)) hj)
    obtain ⟨a,b,ha,na,hb,nb,ab⟩ := split_displacement (big i) enough bound one
    obtain ⟨f,hf,tot⟩ := ih b hb nb
    let g (x : I) := if x=i then a else f x
    have old (x : I) (hx : x∈s) : g x=f x := if_neg (show x≠i from fun eq ↦ hi (eq ▸ hx))
    refine ⟨g,?_,?_⟩
    · intro x hx
      rcases mem_insert.mp hx with rfl|hx
      · simpa [g] using And.intro ha na
      · rw [old x hx]
        exact hf x hx
    · rw [sum_insert hi,sum_congr rfl old,tot]
      simpa [g] using ab

theorem displacement_sum_ne_one {I : Type*} (s : Finset I) (f : I → ℕ) (skip : ∀ i∈s, f i≠1) :
    ∑ i∈s,f i≠1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have a := skip i (mem_insert_self ..)
    have b := ih (fun j hj ↦ skip j (mem_insert_of_mem hj))
    rw [sum_insert hi]
    omega

#print axioms split_displacement
#print axioms distribute_displacement
#print axioms displacement_sum_ne_one
end Erdos478.DiscriminantCharacters
