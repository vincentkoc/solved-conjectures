import Erdos424HofstadterAffineSeeds

/-! Closed formulas for two generated multipliers before reduction modulo a modulus. -/

namespace Erdos424LocalMultiplierPowers

open Erdos424 Erdos424HofstadterAffineSeeds

def first (n : ℕ) : ℕ := (step 2)^[n] 2

def second (n : ℕ) : ℕ := (step 3)^[n] (step 2 ((step 3)^[n] 2))

theorem generated (n : ℕ) (hn : 0 < n) : first n ∈ generatedSet ∧ second n ∈ generatedSet := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  exact ⟨all_two _,second_unit_seed k⟩

theorem first_formula (n : ℕ) : first n = 2^n+1 := by
  unfold first
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ]
    unfold step
    omega

theorem triple_formula (n x : ℕ) (hx : 2 ≤ x) :
    2 * (step 3)^[n] x + 3^n = 2 * 3^n * x + 1 ∧ 2 ≤ (step 3)^[n] x := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    let y := (step 3)^[n] x
    have hy : 2 ≤ y := ih.2
    have he : 2*y + 3^n = 2*3^n*x + 1 := ih.1
    have grow : y < step 3 y := step_grows (by decide) hy
    have hs : step 3 y + 1 = 3*y := by unfold step; omega
    rw [Function.iterate_succ_apply', pow_succ]
    change 2 * step 3 y + 3^n * 3 = 2*(3^n*3)*x+1 ∧ 2 ≤ step 3 y
    constructor
    · nlinarith only [he,hs]
    · omega

theorem second_formula (n : ℕ) : 2 * second n + 3^n = 6*(3^n)^2+1 := by
  obtain ⟨a,b⟩ := triple_formula n 2 (by decide)
  have mid : step 2 ((step 3)^[n] 2) = 3 * 3^n := by
    change 2*((step 3)^[n] 2)-1 = _
    omega
  unfold second
  rw [mid]
  have hp : 0 < (3:ℕ)^n := by positivity
  have low : 2 ≤ 3*3^n := by omega
  have h := (triple_formula n (3*3^n) low).1
  nlinarith only [h]

end Erdos424LocalMultiplierPowers

#print axioms Erdos424LocalMultiplierPowers.first
#print axioms Erdos424LocalMultiplierPowers.second
#print axioms Erdos424LocalMultiplierPowers.generated
#print axioms Erdos424LocalMultiplierPowers.first_formula
#print axioms Erdos424LocalMultiplierPowers.triple_formula
#print axioms Erdos424LocalMultiplierPowers.second_formula
