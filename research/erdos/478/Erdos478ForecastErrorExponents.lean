import Erdos478UniformGapForecasts

/-! # Error exponents below the one-third log-log threshold -/

namespace Erdos478.CollisionPatterns
open Finset Filter Topology Real GapDensity GapSieve BinaryGap BandWeights
noncomputable section

def errorExponent (b : ℝ) := (1-3*b)/3+b*log (3*b)

theorem errorExponent_pos {b : ℝ} (hb : 0<b) (hi : b<1/3) : 0<errorExponent b := by
  let z := 3*b
  have p : 0<z := by dsimp [z]; positivity
  have lt : z<1 := by dsimp [z]; linarith
  have ne : z⁻¹≠1 := fun h => lt.ne (inv_eq_one.mp h)
  have bound := mul_lt_mul_of_pos_left (log_lt_sub_one_of_pos (inv_pos.mpr p) ne) p
  rw [log_inv,mul_sub,mul_inv_cancel₀ p.ne',mul_one] at bound
  dsimp [z] at bound
  unfold errorExponent
  linarith

/-- Every positive coefficient below one third allows a strictly positive decay
exponent, common to all forecasts. -/
theorem below_third (pit : DegreeOnePrimeIdealTheorem) (input : countingInput broad (1/3)) {b A : ℝ}
    (hb : 0<b) (hi : b<1/3) (hA : A<errorExponent b) :
    ∀ᶠ J : ℕ in atTop, ∀ᶠ X : ℕ in atTop, ∀ P : Forecast,
      fraction X (fun p => primeErrors (eligible J) P p≤⌊b*log (log J)⌋₊)<exp (-A*log (log J)) :=
  uniform_prediction pit input (z:=3*b) hb.le (by positivity) (by linarith) hA

/-- Exact prediction throughout the finite segment has prime frequency below
every power (log J)^(-A) with A < 1/3. -/
theorem whole_word (pit : DegreeOnePrimeIdealTheorem) (input : countingInput broad (1/3))
    {A : ℝ} (hA : A<1/3) :
    ∀ᶠ J : ℕ in atTop, ∀ᶠ X : ℕ in atTop, ∀ P : Forecast,
      fraction X (fun p => primeErrors (eligible J) P p=0)<exp (-A*log (log J)) := by
  let z := (1-3*max A 0)/2
  have h : max A 0<1/3 := max_lt hA (by norm_num)
  have zp : 0<z := by dsimp [z]; linarith
  have zl : z≤1 := by dsimp [z]; linarith [le_max_right A 0]
  have rate : A<(1-z)/3+0*log z := by dsimp [z]; linarith [le_max_left A 0]
  simpa using uniform_prediction pit input (b:=0) (z:=z) le_rfl zp zl rate

#print axioms errorExponent_pos
#print axioms below_third
#print axioms whole_word
end
end Erdos478.CollisionPatterns
