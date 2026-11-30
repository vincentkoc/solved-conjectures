import Erdos478TernaryCriticalValues

/-! Both quadratic factors have the same alternating norm in characteristic
three. Only an exponent congruent to one modulo three contributes minus one. -/

namespace Erdos478.PrimeLengthSieve
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharP K 3]

def rootQuadratic (f : K[X]) (c : K) : K :=
  (f.roots.map (fun a => a ^ 2 - c)).prod

theorem ternary_quadratic_products {f : K[X]} (split : f.Splits) (monic : f.Monic)
    (h0 : f.eval 0 = -1) (h1 : f.eval 1 = -1) (hn : f.eval (-1) = -1)
    {i : K} (hi : i ^ 2 = -1) (crit : f.eval i * f.eval (-i) = -1) (n : ℕ) :
    rootQuadratic f (1 + (n : K)) = (if n % 3 = 1 then -1 else 1) ∧
    rootQuadratic f (-(n : K)) = (if n % 3 = 1 then -1 else 1) := by
  have sample (a : K) : rootQuadratic f (a ^ 2) = f.eval a * f.eval (-a) :=
    opposite_root_evaluations split monic a
  have s0 : rootQuadratic f 0 = 1 := by simpa [h0] using sample 0
  have s1 : rootQuadratic f 1 = 1 := by simpa [h1, hn] using sample 1
  have si : rootQuadratic f (-1) = -1 := by simpa [hi, crit] using sample i
  have zero : (3 : K) = 0 := by simpa using (CharP.cast_eq_zero K 3)
  have one_one : (1 : K) + 1 = -1 := by linear_combination zero
  have one_two : (1 : K) + 2 = 0 := by linear_combination zero
  have neg_two : -(2 : K) = 1 := by linear_combination -zero
  have cases : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases cases with h | h | h
  · rw [CharP.cast_eq_mod K 3 n, h]
    simp [s0, s1]
  · rw [CharP.cast_eq_mod K 3 n, h]
    simp [one_one, si]
  · rw [CharP.cast_eq_mod K 3 n, h]
    simp [one_two, neg_two, s0, s1]

#print axioms rootQuadratic
#print axioms ternary_quadratic_products
end
end Erdos478.PrimeLengthSieve
