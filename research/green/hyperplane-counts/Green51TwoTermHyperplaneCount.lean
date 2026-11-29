import Green51AllHyperplaneCounts
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Bounds

/-! # Two-term enumeration in the binary cube -/

open scoped Pointwise

namespace Green51HyperplaneAsymptotic
open Finset Green51HyperplaneRoots Green51HyperplaneForms Filter
open scoped Classical Pointwise Topology
abbrev Half (n : ℕ) := Fin (n+3) → ZMod 2
def scale (n : ℕ) := 2^n
noncomputable def fixed (n : ℕ) := (fixedFamily (Half n)).card
noncomputable def exceptionalSets (n : ℕ) := (among (allForms (ZMod 2 × Half n))).card
def leading (q : ℕ) := (8*q-1) * 3^(4*q)
def correction (q : ℕ) := (8*q-1).choose 2 * 7^(2*q)
noncomputable def remainder (n : ℕ) := fixed n + 1 + correction (scale n) - leading (scale n)

theorem half_size (n : ℕ) : Fintype.card (Half n)=8*scale n := by
  simp [Half, scale, Fintype.card_pi, ZMod.card, pow_add, Nat.mul_comm]

theorem expansion (n : ℕ) :
    fixed n + 1 + correction (scale n) = leading (scale n) + remainder n ∧
    remainder n ≤ ((8*scale n-1).choose 3)*35^(scale n) ∧
    exceptionalSets n + (16*scale n-1).choose 2 = (16*scale n-1)*fixed n := by
  obtain ⟨lower,upper⟩ := fixed_hyperplane (scale n) (half_size n)
  change leading (scale n) ≤ fixed n + 1 + correction (scale n) at lower
  change fixed n + 1 + correction (scale n) ≤ leading (scale n) + _ at upper
  have grouped := all_hyperplanes (V := Half n)
  rw [half_size, show 2*(8*scale n)=16*scale n by omega] at grouped
  exact ⟨by unfold remainder; omega, by unfold remainder; omega, grouped⟩

theorem relative_remainder :
    Tendsto (fun n => (remainder n : ℝ) / 49^(scale n)) atTop (𝓝 0) := by
  have grow : Tendsto scale atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))
  have lim := (tendsto_pow_const_mul_const_pow_of_lt_one 3 (by norm_num : (0:ℝ)≤5/7) (by norm_num : (5:ℝ)/7<1)).comp grow
  have major : Tendsto (fun n => (8:ℝ)^3 * ((scale n:ℝ)^3 * (5/7:ℝ)^scale n)) atTop (𝓝 0) := by
    simpa using lim.const_mul ((8:ℝ)^3)
  apply squeeze_zero (fun n => by positivity) _ major
  intro n
  let q := scale n
  have a : remainder n ≤ (8*q)^3*35^q := by
    apply (expansion n).2.1.trans
    apply Nat.mul_le_mul_right
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) _)
  have h : (remainder n:ℝ) ≤ (8*(q:ℝ))^3*(35:ℝ)^q := by exact_mod_cast a
  change (remainder n:ℝ) /49^q ≤ 8^3*((q:ℝ)^3*(5/7)^q)
  calc
    _ ≤ (8*(q:ℝ))^3*35^q/49^q := div_le_div_of_nonneg_right h (by positivity)
    _ = _ := by rw [mul_div_assoc,←div_pow,show (35:ℝ)/49=5/7 by norm_num]; ring

end Green51HyperplaneAsymptotic

#print axioms Green51HyperplaneAsymptotic.Half
#print axioms Green51HyperplaneAsymptotic.scale
#print axioms Green51HyperplaneAsymptotic.fixed
#print axioms Green51HyperplaneAsymptotic.exceptionalSets
#print axioms Green51HyperplaneAsymptotic.leading
#print axioms Green51HyperplaneAsymptotic.correction
#print axioms Green51HyperplaneAsymptotic.remainder
#print axioms Green51HyperplaneAsymptotic.half_size
#print axioms Green51HyperplaneAsymptotic.expansion
#print axioms Green51HyperplaneAsymptotic.relative_remainder
