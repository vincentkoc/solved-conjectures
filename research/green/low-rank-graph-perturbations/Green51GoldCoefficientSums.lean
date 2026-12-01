import Green52CubicFibres
import Green51GoldForms
import Green51ReciprocalPowerOrbit

/-! # Cubic trace characters with an arbitrary linear term -/

open scoped Pointwise

open Finset Green51FibreBalance Green51QuarticGraphs Green51GoldForms Green52CubicBias
open scoped Classical BigOperators

namespace Green51CompressedCubicRows

variable {K : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K]

theorem cubic_polar (a b h x : K) :
    Algebra.trace F K (a*x^3+b*x) + Algebra.trace F K (a*(h+x)^3+b*(h+x)) =
    bracketForm (Algebra.trace F K) a h x +
      (Algebra.trace F K (a*0^3+b*0)+Algebra.trace F K (a*h^3+b*h)) := by
  change _ = Algebra.trace F K (a*Green51BCHCompression.bracket h x)+_
  simp only [←map_add]
  congr 1
  unfold Green51BCHCompression.bracket
  ring_nf
  reduce_mod_char!

theorem cubic_sum_square {a : K} (nonzero : a ≠ 0) (b : K) :
    (∑ x : K, additive (a*x^3+b*x))^2 ≤ 4*(Fintype.card K:ℤ) := by
  classical
  let B := bracketForm (Algebra.trace F K) a
  have bound := quadratic_sum_sq (fun x : K => Algebra.trace F K (a*x^3+b*x)) B (cubic_polar a b)
  have dim : Module.finrank F B.ker ≤ 2 :=
    radical_bound (Algebra.trace F K) (Algebra.trace_ne_zero F K) absolute_trace_test.1 nonzero
  have card : Nat.card B.ker ≤ 4 := by
    let _ := Fintype.ofFinite B.ker
    rw [Nat.card_eq_fintype_card,Module.card_eq_pow_finrank (K := F),ZMod.card]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) dim
  change (∑ x : K,additive (a*x^3+b*x))^2 ≤ (Fintype.card K:ℤ)*Nat.card B.ker at bound
  exact bound.trans (by simpa only [mul_comm (4:ℤ)] using
    mul_le_mul_of_nonneg_left (by exact_mod_cast card : (Nat.card B.ker:ℤ) ≤ 4) (Int.natCast_nonneg (Fintype.card K)))

theorem cubic_sum_absolute {a : K} (nonzero : a≠0) (b : K) :
    |((∑ x : K,additive (a*x^3+b*x):ℤ):ℝ)| ≤ 2*Real.sqrt (Fintype.card K:ℝ) := by
  have h : (((∑ x : K,additive (a*x^3+b*x):ℤ):ℝ))^2 ≤ 4*(Fintype.card K:ℝ) := by
    exact_mod_cast cubic_sum_square nonzero b
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ Fintype.card K by positivity)
  have pos := Real.sqrt_nonneg (Fintype.card K:ℝ)
  rw [abs_le]
  constructor <;> nlinarith

end Green51CompressedCubicRows

#print axioms Green51CompressedCubicRows.cubic_polar
#print axioms Green51CompressedCubicRows.cubic_sum_square
#print axioms Green51CompressedCubicRows.cubic_sum_absolute
