import FormalConjectures.ErdosProblems.«424»

/-! The affine maps x ↦ ax−1 preserve Hofstadter's set on the tail.
The two equal-input exceptions in the seed orbits are handled explicitly. -/

namespace Erdos424HofstadterAffineSeeds

open Erdos424

theorem step_mono (i : ℕ) : sequenceSet i ⊆ sequenceSet (i+1) :=
  fun _ h => Or.inl h

theorem nested : Monotone sequenceSet := monotone_nat_of_le_succ step_mono

theorem two_mem : 2 ∈ generatedSet := Set.mem_iUnion.mpr ⟨0, by simp [sequenceSet]⟩

theorem three_mem : 3 ∈ generatedSet := Set.mem_iUnion.mpr ⟨0, by simp [sequenceSet]⟩

theorem join {a b : ℕ} (ha : a ∈ generatedSet) (hb : b ∈ generatedSet) (hne : a ≠ b) :
    a*b-1 ∈ generatedSet := by
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp ha
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hb
  exact Set.mem_iUnion.mpr ⟨max i j+1, Or.inr ⟨a,b,nested (le_max_left i j) hi,
    nested (le_max_right i j) hj,hne,rfl⟩⟩

def step (a x : ℕ) : ℕ := a*x-1

theorem step_grows {a x : ℕ} (ha : 2 ≤ a) (hx : 2 ≤ x) : x < step a x := by
  unfold step
  have := Nat.mul_le_mul_right x ha
  omega

theorem tail_iter (a x n : ℕ) (ha : a ∈ generatedSet) (hx : x ∈ generatedSet)
    (ha2 : 2 ≤ a) (hax : a < x) :
    (step a)^[n] x ∈ generatedSet ∧ a < (step a)^[n] x := by
  induction n with
  | zero => exact ⟨hx,hax⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨join ha ih.1 (ne_of_lt ih.2), ih.2.trans (step_grows ha2 (by omega))⟩

theorem all_two (n : ℕ) : (step 2)^[n] 2 ∈ generatedSet := by
  cases n with
  | zero => exact two_mem
  | succ n =>
    rw [Function.iterate_succ_apply]
    exact (tail_iter 2 3 n two_mem three_mem (by decide) (by decide)).1

theorem three_from_two (n : ℕ) : (step 3)^[n+1] 2 ∈ generatedSet ∧
    3 < (step 3)^[n+1] 2 := by
  rw [Function.iterate_succ_apply]
  exact tail_iter 3 5 n three_mem (join three_mem two_mem (by decide)) (by decide) (by decide)

theorem second_unit_seed (n : ℕ) :
    (step 3)^[n+1] (step 2 ((step 3)^[n+1] 2)) ∈ generatedSet := by
  obtain ⟨hx,hg⟩ := three_from_two n
  have hs : 3 < step 2 ((step 3)^[n+1] 2) := hg.trans (step_grows (by decide) (by omega))
  exact (tail_iter 3 _ (n+1) three_mem (join two_mem hx (by omega)) (by decide) hs).1

end Erdos424HofstadterAffineSeeds

#print axioms Erdos424HofstadterAffineSeeds.step_mono
#print axioms Erdos424HofstadterAffineSeeds.nested
#print axioms Erdos424HofstadterAffineSeeds.two_mem
#print axioms Erdos424HofstadterAffineSeeds.three_mem
#print axioms Erdos424HofstadterAffineSeeds.join
#print axioms Erdos424HofstadterAffineSeeds.step
#print axioms Erdos424HofstadterAffineSeeds.step_grows
#print axioms Erdos424HofstadterAffineSeeds.tail_iter
#print axioms Erdos424HofstadterAffineSeeds.all_two
#print axioms Erdos424HofstadterAffineSeeds.three_from_two
#print axioms Erdos424HofstadterAffineSeeds.second_unit_seed
