import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! A four-factor counting inequality for the three collision maps in Katz and Tao's
sum–difference argument (Section 3, arXiv:math/9906097). -/

namespace Green33Projection

open Finset

theorem four_sum {ι : Type*} [Fintype ι] (x p q r s : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (hr : ∀ i, 0 ≤ r i) (hs : ∀ i, 0 ≤ s i)
    (hx : ∀ i, x i ^ 4 ≤ (p i * q i) * (r i * s i)) :
    (∑ i, x i) ^ 4 ≤ ((∑ i, p i) * ∑ i, q i) * ((∑ i, r i) * ∑ i, s i) := by
  let a i := Real.sqrt (p i * q i)
  let b i := Real.sqrt (r i * s i)
  have ha i : a i ^ 2 = p i * q i := Real.sq_sqrt (mul_nonneg (hp i) (hq i))
  have hb i : b i ^ 2 = r i * s i := Real.sq_sqrt (mul_nonneg (hr i) (hs i))
  have hxab i : x i ^ 2 ≤ a i * b i := by
    apply (sq_le_sq₀ (sq_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
    rw [mul_pow, ha, hb, ← pow_mul]
    exact hx i
  have hx' := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (fun i _ => Real.sqrt_nonneg (p i * q i)) (fun i _ => Real.sqrt_nonneg (r i * s i))
    (fun i _ => hxab i)
  have ha' := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (fun i _ => hp i) (fun i _ => hq i) (fun i _ => (ha i).le)
  have hb' := sum_sq_le_sum_mul_sum_of_sq_le_mul univ
    (fun i _ => hr i) (fun i _ => hs i) (fun i _ => (hb i).le)
  calc
    _ = ((∑ i, x i) ^ 2) ^ 2 := by ring
    _ ≤ ((∑ i, a i) * ∑ i, b i) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) hx' _
    _ = (∑ i, a i) ^ 2 * (∑ i, b i) ^ 2 := mul_pow _ _ _
    _ ≤ _ := mul_le_mul ha' hb' (sq_nonneg _) (mul_nonneg
      (sum_nonneg fun i _ => hp i) (sum_nonneg fun i _ => hq i))

#print axioms four_sum

end Green33Projection
