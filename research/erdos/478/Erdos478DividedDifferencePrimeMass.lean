import Erdos478TrimmedDistanceFactorials

/-! After deleting at most one pivot per degree, the q-adic mass of
every remaining subcollection is bounded by twice the degree times v_q(N!). -/
namespace Erdos478.TrimmedSchur
open Finset Polynomial
open scoped Polynomial

def value (g : ℤ[X]) (M i : ℕ) : ℤ := g.eval ((M:ℤ)+(i:ℤ))

theorem trim_prime {q : ℕ} (prime : q.Prime) (M N d : ℕ) (g : ℤ[X]) (mon : g.Monic)
    (deg : g.natDegree=d) (S : Finset ℕ) (sub : S⊆range N) :
    ∃ T⊆S,T.card≤d ∧ ∀ R⊆S,Disjoint R T →
      (∀ i∈R,value g M i≠0) ∧ (∑ i∈R,ord q (value g M i))≤d*(2*N.factorial.factorization q) := by
  classical
  induction d generalizing g S with
  | zero =>
    obtain rfl := eq_one_of_monic_natDegree_zero mon deg
    exact ⟨∅,empty_subset _,by simp,fun R _ _ ↦ by simp [value,ord]⟩
  | succ d ih =>
    by_cases emp : S.Nonempty
    · obtain ⟨a,ha,pivot⟩ := pick_pivot prime S emp (value g M)
      let h := difference g ((M:ℤ)+a)
      obtain ⟨hm,hd⟩ := difference_monic mon deg ((M:ℤ)+a)
      obtain ⟨P,hP,cp,rest⟩ := ih h hm hd (S.erase a) ((erase_subset a S).trans sub)
      refine ⟨insert a P,insert_subset ha (hP.trans (erase_subset a S)),(card_insert_le ..).trans (by omega),?_⟩
      intro R hR dis
      have miss : a∉R := fun hr ↦ disjoint_left.mp dis hr (mem_insert_self ..)
      have disP : Disjoint R P := dis.mono_right (subset_insert ..)
      obtain ⟨nz,mass⟩ := rest R (fun i hi ↦ mem_erase.mpr ⟨fun eq ↦ miss (eq ▸ hi),hR hi⟩) disP
      have each (i : ℕ) (hi : i∈R) :
          value g M i≠0 ∧ ord q (value g M i)≤ord q ((i:ℤ)-a)+ord q (value h M i) := by
        have eq := difference_eval g ((M:ℤ)+a) ((M:ℤ)+i)
        rw [add_sub_add_left_eq_sub] at eq
        have pair := pivot i (hR hi)
        apply pivot_step prime eq pair.1 pair.2
        exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast (show i≠a from fun eq ↦ miss (eq ▸ hi)))) (nz i hi)
      refine ⟨fun i hi ↦ (each i hi).1,?_⟩
      calc
        _ ≤ ∑ i∈R,(ord q ((i:ℤ)-a)+ord q (value h M i)) := sum_le_sum fun i hi ↦ (each i hi).2
        _ = _ := sum_add_distrib
        _ ≤ 2*N.factorial.factorization q+d*(2*N.factorial.factorization q) :=
          Nat.add_le_add (distances_bound q N a (mem_range.mp (sub ha)) R (hR.trans sub) miss) mass
        _ = _ := by ring
    · have eq := not_nonempty_iff_eq_empty.mp emp
      subst S
      refine ⟨∅,Subset.rfl,by simp,?_⟩
      intro R hr _
      obtain rfl := subset_empty.mp hr
      simp

end Erdos478.TrimmedSchur

#print axioms Erdos478.TrimmedSchur.value
#print axioms Erdos478.TrimmedSchur.trim_prime
