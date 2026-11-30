import Erdos478TernarySlopeProducts
import Erdos478TernarySlopeDiscriminant

/-! The derivative product of each centered factorial-gap polynomial
in a splitting field containing a square root of minus one. -/

namespace Erdos478.PrimeLengthSieve
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharP K 3]

theorem centered_first_slopes {f : K[X]} (split : f.Splits) (monic : f.Monic)
    (odd : Odd f.natDegree) {i : K} (hi : i ^ 2 = -1) (m : ℕ) (even : Even (m + 1))
    (form : f = X * ternaryCore ^ (m + 1) - 1) :
    (f.roots.map (fun a => f.derivative.eval a)).prod =
      if (m + 1) % 3 = 1 then -1 else 1 := by
  have h0 : f.eval 0 = -1 := by simp [form, ternaryCore]
  have h1 : f.eval 1 = -1 := by simp [form, ternaryCore]
  have hn : f.eval (-1) = -1 := by norm_num [form, ternaryCore]
  have crit : f.eval i * f.eval (-i) = -1 := by
    simpa [form, ternaryCore] using first_critical_pair hi even
  rw [first_slope_product split monic odd h0 h1 hn m form]
  simpa only [rootQuadratic, Nat.cast_add, Nat.cast_one] using
    (ternary_quadratic_products split monic h0 h1 hn hi crit (m + 1)).1

theorem centered_second_slopes {f : K[X]} (split : f.Splits) (monic : f.Monic)
    (odd : Odd f.natDegree) {i : K} (hi : i ^ 2 = -1) (m : ℕ) (parity : Odd (m + 1))
    (form : f = (X ^ 2 - 1) * ternaryCore ^ (m + 1) - 1) :
    (f.roots.map (fun a => f.derivative.eval a)).prod =
      -(if (m + 1) % 3 = 1 then -1 else 1) := by
  have h0 : f.eval 0 = -1 := by simp [form, ternaryCore]
  have h1 : f.eval 1 = -1 := by simp [form, ternaryCore]
  have hn : f.eval (-1) = -1 := by norm_num [form, ternaryCore]
  have crit : f.eval i * f.eval (-i) = -1 := by
    simpa [form, ternaryCore] using second_critical_pair hi parity
  rw [second_slope_product split monic odd h0 h1 hn m form]
  congr 1
  simpa only [rootQuadratic, Nat.cast_add, Nat.cast_one, sub_neg_eq_add] using
    (ternary_quadratic_products split monic h0 h1 hn hi crit (m + 1)).2

#print axioms centered_first_slopes
#print axioms centered_second_slopes
end
end Erdos478.PrimeLengthSieve
