import Erdos424HofstadterAffineSeeds

/-! The pinned distinct-input recursion contains no natural congruent to one modulo three. -/

namespace Erdos424CongruenceObstruction

open Erdos424

theorem stages (n : ℕ) {x : ℕ} (hx : x ∈ sequenceSet n) : 2 ≤ x ∧ x%3 ≠ 1 := by
  induction n generalizing x with
  | zero =>
    change x = 2 ∨ x ∈ ({3} : Set ℕ) at hx
    rcases hx with e|e
    · subst x; decide
    · have : x = 3 := e
      subst x; decide
  | succ n ih =>
    rcases hx with hold|⟨a,b,ha,hb,_,rfl⟩
    · exact ih hold
    · obtain ⟨ha2,ha3⟩ := ih ha
      obtain ⟨hb2,hb3⟩ := ih hb
      have hp : 4 ≤ a*b := Nat.mul_le_mul ha2 hb2
      refine ⟨by omega,?_⟩
      have eq := congrArg (· % 3) (Nat.sub_add_cancel (show 1 ≤ a*b by omega))
      rw [Nat.add_mod, Nat.mul_mod a b 3] at eq
      have ea : a%3=0 ∨ a%3=2 := by omega
      have eb : b%3=0 ∨ b%3=2 := by omega
      rcases ea with h|h <;> rcases eb with k|k <;> rw [h,k] at eq <;> omega

theorem generated {x : ℕ} (hx : x ∈ generatedSet) : 2 ≤ x ∧ x%3 ≠ 1 := by
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hx
  exact stages n hn

end Erdos424CongruenceObstruction

#print axioms Erdos424CongruenceObstruction.stages
#print axioms Erdos424CongruenceObstruction.generated
