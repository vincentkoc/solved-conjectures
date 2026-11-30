import FormalConjectures.Wikipedia.BetrothedNumbers
import AlmostPerfectSquareShape
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-! Prime divisors shared by a same-parity betrothed number and its divisor sum. -/
namespace BetrothedNumbers.ParitySieve

open scoped ArithmeticFunction.sigma

theorem original_type : (type_of% @BetrothedNumbers.same_parity_betrothed) ↔
    ∃ m n : ℕ, m≠n ∧ IsBetrothed m n ∧ (Even m ↔ Even n) := Iff.rfl

theorem partner_shape {m n : ℕ} (pair : IsBetrothed m n) (par : Even m ↔ Even n) :
    ∃ d b : ℕ, (d=1 ∨ d=2) ∧ 0 < b ∧ n=d*b^2 := by
  apply AlmostPerfectNumbers.NegativeShift.square_shape
  rw [pair.right,Nat.odd_iff]
  simp only [Nat.even_iff] at par
  omega

theorem excluded_common_prime {m n p : ℕ} (pair : IsBetrothed m n)
    (par : Even m ↔ Even n) (prime : p.Prime) (residue : p%8=7) (div : p∣m) :
    ¬ p∣σ 1 m := by
  let : Fact p.Prime := ⟨prime⟩
  intro divides
  obtain ⟨d,b,hd,_,hn⟩ := partner_shape pair par
  have mz := (ZMod.natCast_eq_zero_iff m p).2 div
  rw [pair.left,hn] at divides
  have eq := (ZMod.natCast_eq_zero_iff _ p).2 divides
  push_cast at eq
  rw [mz,zero_add] at eq
  rcases hd with rfl|rfl
  · have sq : (b : ZMod p)^2= -1 := by norm_num at eq; linear_combination eq
    have h := ZMod.mod_four_ne_three_of_sq_eq_neg_one sq
    omega
  · have neg : IsSquare (-2 : ZMod p) := by
      refine ⟨2*(b:ZMod p),?_⟩
      norm_num at eq
      linear_combination -2*eq
    have h := (ZMod.exists_sq_eq_neg_two_iff (by omega : p≠2)).mp neg
    omega

#print axioms BetrothedNumbers.ParitySieve.original_type
#print axioms BetrothedNumbers.ParitySieve.partner_shape
#print axioms BetrothedNumbers.ParitySieve.excluded_common_prime

end BetrothedNumbers.ParitySieve
