import SolitaryAbundancyProduct
import SolitaryPairedHeight
import SolitaryTenEquation

/-! Explicit height in terms of the number of distinct prime factors, for the original abundancy equation. -/
open Finset
open scoped ArithmeticFunction.sigma
namespace SolitaryNumber.ClubHeight

/-- A numerical bound for any odd solution with at most k distinct prime factors. -/
def height (A B k : ℕ) := (max 1 (max A B*k))^(4^k-1)

theorem odd_height {n A B : ℕ} (hn : Odd n) (ha : 0 < A) (eq : A*n=B*σ 1 n) :
    n*(∏ p ∈ n.primeFactors,p)^2 ≤ (max A B*n.primeFactors.card)^(4^n.primeFactors.card-1) := by
  have nz : n ≠ 0 := by intro h; simp [h] at hn
  have b := paired_product_bound ha (odd_factors hn)
    (fun p hp => (Nat.prime_of_mem_primeFactors hp).one_lt) (event_gt n) (event_inj n)
    (event_geometry n) (fun p hp => (odd_factors hn p hp).pow) (euler_join nz eq)
  rw [event_product nz,event_card,pow_mul] at b
  simpa only [show 2^2=(4 : ℕ) by decide] using b

theorem le_height {n A B K : ℕ} (hn : Odd n) (ha : 0 < A) (eq : A*n=B*σ 1 n)
    (hk : n.primeFactors.card ≤ K) : n ≤ height A B K := by
  have radical : 0 < ∏ p ∈ n.primeFactors,p :=
    prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have rb : 0 < (∏ p ∈ n.primeFactors,p)^2 := pow_pos radical _
  refine (Nat.le_mul_of_pos_right n rb).trans ((odd_height hn ha eq).trans ?_)
  unfold height
  apply (Nat.pow_le_pow_left (le_trans (Nat.mul_le_mul_left _ hk) (le_max_right 1 _)) _).trans
  apply Nat.pow_le_pow_right (by omega)
  exact Nat.sub_le_sub_right (Nat.pow_le_pow_right (by decide) hk) 1

theorem odd_friendly_height {n m : ℕ} (h : Friendly n m) (ho : Odd n) :
    n*(∏ p ∈ n.primeFactors,p)^2 ≤
      (max (σ 1 m) m*n.primeFactors.card)^(4^n.primeFactors.card-1) := by
  obtain ⟨_,hm,eq⟩ := h
  apply odd_height ho (ArithmeticFunction.sigma_pos 1 m hm.ne')
  simpa [Nat.mul_comm] using eq.symm

theorem original_ten_height {n : ℕ} (h : Friendly n 10) (ne : n ≠ 10) :
    n*(∏ p ∈ n.primeFactors,p)^2 ≤ (9*n.primeFactors.card)^(4^n.primeFactors.card-1) := by
  have ho : Odd n := Nat.not_even_iff_odd.mp (fun ev => ne (friendly_ten_even h ev))
  exact odd_height ho (by decide : 0 < 9) ((friendly_ten_iff n).mp h).2.symm

theorem original_ten_finite (K : ℕ) : {n : ℕ | Friendly n 10 ∧ n.primeFactors.card ≤ K}.Finite := by
  apply (Set.finite_Iic (max 10 (height 9 5 K))).subset
  rintro n ⟨h,hk⟩
  change n ≤ _
  by_cases same : n=10
  · rw [same]; exact le_max_left ..
  · have ho : Odd n := Nat.not_even_iff_odd.mp (fun ev => same (friendly_ten_even h ev))
    exact (le_height ho (by decide : 0 < 9) ((friendly_ten_iff n).mp h).2.symm hk).trans (le_max_right ..)

#print axioms SolitaryNumber.ClubHeight.odd_height
#print axioms SolitaryNumber.ClubHeight.le_height
#print axioms SolitaryNumber.ClubHeight.odd_friendly_height
#print axioms SolitaryNumber.ClubHeight.original_ten_height
#print axioms SolitaryNumber.ClubHeight.original_ten_finite
end SolitaryNumber.ClubHeight
