import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer

/-! An odd element normally generates the full permutation group on
four or five letters. A conjugate of the element times its square can
be chosen to be a transposition in both degrees. -/
namespace CunninghamChain.QuinticBanks
open Equiv Equiv.Perm Subgroup
open scoped commutatorElement

def OddWitness (n : ℕ) := ∀ x : Perm (Fin n),sign x≠1 →
  ∃ a b : Fin n,((swap a b)*x*(swap a b)*(x*x)).IsSwap

set_option maxRecDepth 15000 in
set_option maxHeartbeats 6000000 in
theorem four_witness : OddWitness 4 := by unfold OddWitness Equiv.Perm.IsSwap;decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 8000000 in
theorem five_witness : OddWitness 5 := by unfold OddWitness Equiv.Perm.IsSwap;decide +kernel

theorem top_of_swap {n : ℕ} (N : Subgroup (Perm (Fin n))) (normal : N.Normal)
    {s : Perm (Fin n)} (member : s∈N) (tr : s.IsSwap) : N=⊤ := by
  apply top_unique
  rw [←closure_isSwap,closure_le]
  intro x hx
  obtain ⟨a,b,ab,rfl⟩ := tr
  obtain ⟨c,d,cd,rfl⟩ := hx
  obtain ⟨h,eq⟩ := isConj_iff.mp (isConj_swap ab cd)
  exact eq ▸ normal.conj_mem _ member h

theorem normal_odd_top {n : ℕ} (w : OddWitness n) (N : Subgroup (Perm (Fin n))) (normal : N.Normal)
    (odd : ∃ x∈N,sign x≠1) : N=⊤ := by
  obtain ⟨x,hx,s⟩ := odd
  obtain ⟨a,b,ok⟩ := w x s
  apply top_of_swap N normal _ ok
  refine N.mul_mem ?_ (N.mul_mem hx hx)
  simpa only [swap_inv] using normal.conj_mem x hx (swap a b)

theorem four_even_commutator : (sign : Perm (Fin 4) →* ℤˣ).ker≤commutator (Perm (Fin 4)) := by
  have cert : ∀ x : Perm (Fin 4),sign x=1 → ∃ a b : Perm (Fin 4),⁅a,b⁆=x := by decide +kernel
  intro x hx
  obtain ⟨a,b,rfl⟩ := cert x hx
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

theorem five_even_commutator : (sign : Perm (Fin 5) →* ℤˣ).ker≤commutator (Perm (Fin 5)) := by
  rw [alternatingGroup.commutator_perm_eq (by simp : 5≤Nat.card (Fin 5))]
  exact fun _ h => h

#print axioms four_witness
#print axioms five_witness
#print axioms normal_odd_top
#print axioms four_even_commutator
end CunninghamChain.QuinticBanks
