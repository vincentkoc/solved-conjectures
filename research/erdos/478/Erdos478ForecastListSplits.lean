import Mathlib.Tactic

/-! # The number of forecasts lost when both next answers are represented -/

namespace Erdos478.CollisionPatterns
noncomputable section

def live (a : ℕ) : ℝ := if a=0 then 0 else 1

def divided (a b : ℕ) : ℝ := if a=0 ∨ b=0 then 0 else 1

def excess (a : ℕ) : ℝ := (a:ℝ)-live a

theorem live_nonneg (a : ℕ) : 0≤live a := by unfold live; split_ifs <;> norm_num

theorem divided_le_live (a b : ℕ) : divided a b≤live (a+b) := by
  by_cases ha : a=0 <;> by_cases hb : b=0 <;> simp [divided,live,ha,hb]

theorem excess_nonneg (a : ℕ) : 0≤excess a := by
  cases a <;> simp [excess,live]

theorem live_choice (a b : ℕ) (answer : Bool) :
    live (if answer then a else b)=live (a+b)-
      (if answer=decide (a=0) then live (a+b)-divided a b else 0) := by
  cases answer <;> by_cases ha : a=0 <;> by_cases hb : b=0 <;>
    simp [ha,hb,live,divided]

/-- At a split, each possible answer consumes at least one excess forecast.
At all other steps the excess can only decrease. -/
theorem divided_le_loss (a b : ℕ) (answer : Bool) :
    divided a b≤excess (a+b)-excess (if answer then a else b) := by
  cases answer <;> by_cases ha : a=0 <;> by_cases hb : b=0 <;>
    simp [divided,excess,live,ha,hb] <;> omega

#print axioms live_choice
#print axioms divided_le_loss
end
end Erdos478.CollisionPatterns
