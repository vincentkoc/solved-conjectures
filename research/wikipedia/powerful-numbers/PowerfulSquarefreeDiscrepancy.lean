import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! Eventwise upper and lower bounds for a normalized count dominated by its limiting law. -/

set_option pp.fullNames true

namespace PowerfulNumbersDensity.SquarefreeLaw

/-- Domination on an event and its complement bounds the change of probability after normalization. -/
theorem event_discrepancy {q x y : ℝ} (hq : q ≤ 1) (hx : 0 ≤ x) (hx' : x ≤ 1)
    (event : q * x ≤ y) (complement : q * (1-x) ≤ 1-y) :
    |x-y| ≤ 1-q := by
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hq) hx]
  · nlinarith [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hx')]

/-- A set carrying almost all model mass, with small rounding loss, witnesses the upper bound. -/
theorem cutoff_witness {q x y tail loss : ℝ} (hq : 0 < q) (hq' : q ≤ 1)
    (complement : q * (1-x) ≤ 1-y) (ht : 1-y ≤ tail) (hl : y-q*x ≤ loss) :
    (1-q) - ((1-q)*tail/q + loss) ≤ x-y := by
  have hsmall : 1-x ≤ tail/q := (le_div_iff₀ hq).2 (by linarith)
  have h := mul_le_mul_of_nonneg_left hsmall (sub_nonneg.mpr hq')
  rw [← mul_div_assoc] at h
  nlinarith

#print axioms PowerfulNumbersDensity.SquarefreeLaw.event_discrepancy
#print axioms PowerfulNumbersDensity.SquarefreeLaw.cutoff_witness

end PowerfulNumbersDensity.SquarefreeLaw
