import LemoineRepresentationCounts
import Mathlib.NumberTheory.Bertrand

/-! # A quantitative form of the central-binomial argument for Bertrand's postulate

The prime ranges follow the proof of Bertrand's postulate in Mathlib by
Patrick Stevens and Bolton Bailey. We retain the contribution above n. -/

open Finset Nat
namespace Lemoine.RepresentationCounts

def dyadicPrimes (n : ℕ) := (Ioc n (2*n)).filter Nat.Prime

private theorem indicator_product (s t : Finset ℕ) (sub : s ⊆ t) (w : ℕ → ℕ) :
    (∏ p ∈ t, if p ∈ s then w p else 1) = ∏ p ∈ s,w p := by
  rw [←prod_filter,filter_mem_eq_inter,inter_eq_right.mpr sub]

/-- Small primes contribute at most one factor 2n each, middle primes
give a primorial, and every prime above n contributes at most 2n. -/
theorem binomial_dyadic_bound (n : ℕ) (hn : 2<n) :
    n.centralBinom ≤ (2*n)^((2*n).sqrt+1)*4^(2*n/3)*(2*n)^(dyadicPrimes n).card := by
  classical
  let T := range (2*n+1)
  let U := range ((2*n).sqrt+1)
  let M := (2*n/3).primesLE
  let P := dyadicPrimes n
  let a (p : ℕ) := if p ∈ U then 2*n else 1
  let b (p : ℕ) := if p ∈ M then p else 1
  let c (p : ℕ) := if p ∈ P then 2*n else 1
  have us : U ⊆ T := range_mono (by have := sqrt_le_self (2*n); omega)
  have ms : M ⊆ T := fun p h ↦ mem_range.mpr (by have := Nat.le_of_mem_primesLE h; dsimp [M] at *; omega)
  have ps : P ⊆ T := fun p h ↦ mem_range.mpr (Nat.lt_succ_of_le (mem_Ioc.mp (mem_filter.mp h).1).2)
  have ap (p : ℕ) : 1 ≤ a p := by dsimp [a]; split <;> omega
  have bp (p : ℕ) : 1 ≤ b p := by
    dsimp [b]
    split
    · rename_i h
      exact (Nat.prime_of_mem_primesLE h).one_le
    · omega
  have cp (p : ℕ) : 1 ≤ c p := by dsimp [c]; split <;> omega
  have point (p : ℕ) (ht : p ∈ T) : p^(n.centralBinom.factorization p) ≤ a p*b p*c p := by
    have upper : p ≤ 2*n := Nat.le_of_lt_succ (mem_range.mp ht)
    have maxp : p^(n.centralBinom.factorization p) ≤ 2*n :=
      Nat.pow_factorization_choose_le (by omega : 0 < 2*n)
    by_cases hu : p ∈ U
    · have e : a p=2*n := if_pos hu
      exact maxp.trans (e ▸ le_trans (Nat.le_mul_of_pos_right _ (bp p)) (Nat.le_mul_of_pos_right _ (cp p)))
    by_cases pr : p.Prime
    · by_cases hm : p≤2*n/3
      · have e : b p=p := if_pos (Nat.mem_primesLE.mpr ⟨hm,pr⟩)
        have ab : (2*n).sqrt < p := by simpa [U] using hu
        have powle : p^(n.centralBinom.factorization p) ≤ p :=
          (Nat.pow_le_pow_right pr.pos (Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp ab))).trans (pow_one _).le
        have middle : b p ≤ a p*b p*c p := (Nat.le_mul_of_pos_left _ (ap p)).trans (Nat.le_mul_of_pos_right _ (cp p))
        exact (powle.trans_eq e.symm).trans middle
      · by_cases low : p ≤ n
        · rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn low (by omega),pow_zero]
          exact Nat.mul_pos (Nat.mul_pos (ap p) (bp p)) (cp p)
        · have e : c p=2*n := if_pos (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,upper⟩,pr⟩)
          exact maxp.trans (e ▸ Nat.le_mul_of_pos_left _ (Nat.mul_pos (ap p) (bp p)))
    · rw [Nat.factorization_eq_zero_of_not_prime _ pr,pow_zero]
      exact Nat.mul_pos (Nat.mul_pos (ap p) (bp p)) (cp p)
  have bounds := prod_le_prod' point
  rw [n.prod_pow_factorization_centralBinom,prod_mul_distrib,prod_mul_distrib] at bounds
  dsimp only [a,b,c] at bounds
  rw [indicator_product U T us,indicator_product M T ms,indicator_product P T ps,prod_const,prod_const,
    show U.card=(2*n).sqrt+1 from card_range _] at bounds
  exact bounds.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (primorial_le_four_pow (2*n/3))))

end Lemoine.RepresentationCounts

#print axioms Lemoine.RepresentationCounts.binomial_dyadic_bound
