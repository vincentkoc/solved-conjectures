import CunninghamJonesQuadraticRemainderTest

/-! A periodic quadratic-factor test valid for both Jones constants modulo five. -/
namespace CunninghamChain.JonesDegreeTests

def goodResidue (r : ℕ) : Prop := r%30∈([3,5,9,11,15,21,23,29] : List ℕ)
instance (r : ℕ) : Decidable (goodResidue r) := by unfold goodResidue;infer_instance

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

theorem block_returns : ∀ u v : ZMod 5,v≠0 → geometricPair u v 120=(0,0) := by
  decide +kernel

theorem geometric_period {u v : ZMod 5} (hv : v≠0) :
    Function.Periodic (geometricPair u v) 120 := by
  intro n
  induction n with
  | zero => exact block_returns u v hv
  | succ n ih =>
    change (1+v*(geometricPair u v (n+120)).2,
      (geometricPair u v (n+120)).1+u*(geometricPair u v (n+120)).2)=_
    rw [ih]
    rfl

theorem degree_residue_tests : ∀ q : Fin 60, goodResidue q.val →
    ∀ u v : ZMod 5, remainderPair u v 1 (2*q.val)≠(0,0) ∧
      remainderPair u v 2 (2*q.val)≠(0,0) := by decide +kernel

theorem no_quadratic_pair {q : ℕ} (good : goodResidue q) {m : ZMod 5}
    (hm : m=1 ∨ m=2) (u v : ZMod 5) : remainderPair u v m (2*q)≠(0,0) := by
  by_cases zero : v=0
  · subst v
    rcases hm with rfl|rfl <;> simp [remainderPair,show (1:ZMod 5)≠0 by decide, show (2:ZMod 5)≠0 by decide]
  let r : Fin 60 := ⟨q%60,Nat.mod_lt _ (by decide)⟩
  have reduce : (2*q)%120=2*r.val := by dsimp [r];omega
  have same := (geometric_period (u:=u) zero).map_mod_nat (2*q)
  rw [reduce] at same
  have test := degree_residue_tests r (by
    change q%60%30∈([3,5,9,11,15,21,23,29]:List ℕ)
    rwa [Nat.mod_mod_of_dvd q (by decide : 30∣60)]) u v
  rcases hm with rfl|rfl
  · simpa only [remainderPair,same] using test.1
  · simpa only [remainderPair,same] using test.2

#print axioms no_quadratic_pair
end CunninghamChain.JonesDegreeTests
