import Erdos478PolynomialCollisionSeparation

/-! # An explicit finite bound for the exceptional prime count at two power scales -/
namespace Erdos478.PrimeSpacing
open Real Finset
open scoped Classical
noncomputable section

/-- For every cutoff beyond A+B+2 the exceptional set has cardinality at
most a constant times X^(4a+b), including the primes below that threshold. -/
theorem polynomial_count {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (small : 4*a+b<1) (pos : 0<4*a+b)
    (A B : ℕ) {N : ℕ} (cut : A+B+2≤N) :
    ((exceptional N (powerCut A a) (powerCut B b)).card : ℝ) ≤
      (1+2*((B:ℝ)+1)*(A:ℝ)^4/(4*a+b))*(N:ℝ)^(4*a+b) := by
  let X : ℝ := N
  let d := 4*a+b
  let C := 2*((B:ℝ)+1)*(A:ℝ)^4
  let E := exceptional N (powerCut A a) (powerCut B b)
  let upper := E.filter fun p : ℕ => X^d≤(p:ℝ)
  have nx : 1<X := by dsimp [X];exact_mod_cast (by omega : 1<N)
  have xx : 0<X := by linarith
  have pp : 0<X^d := Real.rpow_pos_of_pos xx _
  have cover : E⊆Icc 1 ⌊X^d⌋₊ ∪ upper := by
    intro p hp
    by_cases hi : X^d≤(p:ℝ)
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,hi⟩)
    · have prime := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
      exact mem_union_left _ (mem_Icc.mpr ⟨prime.one_lt.le,Nat.le_floor (le_of_not_ge hi)⟩)
  have size := (card_le_card cover).trans (card_union_le ..)
  rw [Nat.card_Icc] at size
  simp only [Nat.add_sub_cancel] at size
  have low : (E.card:ℝ)≤X^d+upper.card := by
    have bound : (E.card:ℝ)≤(⌊X^d⌋₊:ℝ)+upper.card := by exact_mod_cast size
    linarith [Nat.floor_le pp.le]
  have hi := high_prime_bound N (powerCut_mono A ha) (powerCut_mono B hb) pp
  have budgetBound := budget_power_bound ha hb small A B cut
  have sum : (upper.card:ℝ)*log (X^d) ≤ C*X^d*log X := hi.trans budgetBound
  rw [Real.log_rpow xx] at sum
  have cancel : (upper.card:ℝ)*d≤C*X^d := by
    apply le_of_mul_le_mul_right _ (Real.log_pos nx)
    simpa only [mul_assoc] using sum
  change (E.card:ℝ)≤(1+C/d)*X^d
  have dd : 0<d := pos
  have up : (upper.card:ℝ)≤(C/d)*X^d := by
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ dd).mpr cancel
  linarith only [low,up]

#print axioms polynomial_count
end
end Erdos478.PrimeSpacing
