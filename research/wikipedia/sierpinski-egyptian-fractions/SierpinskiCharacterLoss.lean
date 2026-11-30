import SierpinskiPrimeGreedyCount
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! # A uniform multiplicity bound whenever a negative character occurs -/

namespace SierpinskiEgyptianFractionConjecture.FixedFirst
open Finset

theorem square_divisors {A : ℕ} (ha : A ≠ 0) :
    (A^2).divisors.card=∏ p ∈ A.primeFactors, (2*A.factorization p+1) := by
  rw [Nat.card_divisors (pow_ne_zero _ ha),Nat.primeFactors_pow A (by decide : 2≠0)]
  simp [Nat.factorization_pow]

theorem ternary_bound {A : ℕ} (ha : A ≠ 0) :
    3^A.primeFactors.card ≤ (A^2).divisors.card := by
  rw [square_divisors ha,←Finset.prod_const]
  apply prod_le_prod'
  intro p hp
  have pos : 0 < A.factorization p := by
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp (Nat.support_factorization A ▸ hp))
  omega

theorem bias_nonneg (A t : ℕ) : 0 ≤ bias A t := by
  apply prod_nonneg
  intro q _
  split <;> positivity

theorem bias_loss {A t q : ℕ} (ha : A ≠ 0) (hq : q ∈ A.primeFactors) (neg : q%t ≠ 1) :
    3*bias A t ≤ ((A^2).divisors.card:ℤ) := by
  let F := A.primeFactors
  let w (p : ℕ) : ℤ := 2*A.factorization p+1
  let b (p : ℕ) : ℤ := if p%t=1 then w p else 1
  have pos (p : ℕ) : 1 ≤ w p := by dsimp [w];omega
  have bn (p : ℕ) : 0 ≤ b p := by dsimp [b,w]; split <;> positivity
  have le (p : ℕ) : b p ≤ w p := by dsimp [b]; split <;> first | rfl | exact pos p
  have rest : ∏ p ∈ F.erase q, b p ≤ ∏ p ∈ F.erase q, w p :=
    prod_le_prod (fun p _ ↦ bn p) (fun p _ ↦ le p)
  have vpos : A.factorization q ≠ 0 := Finsupp.mem_support_iff.mp (Nat.support_factorization A ▸ hq)
  have three : 3 ≤ w q := by dsimp [w];omega
  rw [square_divisors ha,Nat.cast_prod]
  push_cast
  change 3*(∏ p ∈ F,b p) ≤ ∏ p ∈ F,w p
  rw [←mul_prod_erase F b hq,←mul_prod_erase F w hq,show b q=1 by simp [b,neg],one_mul]
  exact mul_le_mul three rest (prod_nonneg fun p _ ↦ bn p) (zero_le_one.trans (pos _))

/-- For the exceptional residue, one negative prime divisor of the residual
denominator suffices to retain at least one sixth of all square divisors. -/
theorem six_times_count {p : ℕ} (hp : p.Prime) (large : 5 < p)
    (good : remainder p=4 → ∃ q ∈ (p*first p).primeFactors, q%4 ≠ 1) :
    3^(p*first p).primeFactors.card ≤ 6*(tails p (first p)).ncard := by
  let A := p*first p
  have ha : A ≠ 0 := by dsimp [A,first];positivity
  have count := prime_count hp large
  change (4:ℤ)*(tails p (first p)).ncard=if remainder p ≤ 2 then 2*(((A^2).divisors.card:ℤ)+1)
    else if remainder p=3 then (A^2).divisors.card+bias A 3 else (A^2).divisors.card-bias A 4 at count
  have low := ternary_bound ha
  have keep : ((A^2).divisors.card:ℤ) ≤ 6*(tails p (first p)).ncard := by
    split at count
    · omega
    · split at count
      · have := bias_nonneg A 3
        omega
      · obtain ⟨_,hi,_⟩ := prime_remainder hp large
        obtain ⟨q,hq,neg⟩ := good (by omega)
        have := bias_loss ha hq neg
        omega
  exact low.trans (by exact_mod_cast keep)

end SierpinskiEgyptianFractionConjecture.FixedFirst

#print axioms SierpinskiEgyptianFractionConjecture.FixedFirst.square_divisors
#print axioms SierpinskiEgyptianFractionConjecture.FixedFirst.ternary_bound
#print axioms SierpinskiEgyptianFractionConjecture.FixedFirst.bias_loss
#print axioms SierpinskiEgyptianFractionConjecture.FixedFirst.six_times_count
