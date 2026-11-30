import FormalConjectures.Wikipedia.AlmostPerfectNumbers
import QuasiperfectPrimeSpacing

/-! # Prime-factor spacing for the negative unit shift of the divisor sum -/

namespace AlmostPerfectNumbers.NegativeShift
open Nat Finset
open scoped ArithmeticFunction.sigma

def OddSigmaMinusOne (n : ℕ) : Prop := Odd (σ 1 n) ∧ n ∣ σ 1 n+1

theorem original_in_class {n : ℕ} (h : AlmostPerfect n) : OddSigmaMinusOne n := by
  change 1+σ 1 n=2*n at h
  refine ⟨⟨n-1,by omega⟩,⟨2,by omega⟩⟩

private theorem sigma_budget {a n : ℕ} (hn : 0<n) (ha : a∣n) :
    σ 1 a ≤ a*n.divisors.card := by
  rw [ArithmeticFunction.sigma_one_apply]
  calc
    _ ≤ ∑ _ ∈ a.divisors, a := sum_le_sum (fun d hd ↦ Nat.le_of_dvd
      (by apply Nat.pos_of_ne_zero; intro z; simp [z,hn.ne'] at ha) (Nat.mem_divisors.mp hd).1)
    _ = a*a.divisors.card := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card (Nat.divisors_subset_of_dvd hn.ne' ha))

theorem quotient_bound {n k : ℕ} (hn : 0<n) (eq : σ 1 n+1=k*n) :
    k ≤ n.divisors.card+1 := by
  have h := sigma_budget hn (dvd_refl n)
  exact Nat.le_of_mul_le_mul_right (show k*n ≤ (n.divisors.card+1)*n by
    nlinarith only [h,eq,hn]) hn

/-- A coprime prefix restricts the next prime independently of the congruence quotient. -/
theorem prime_spacing {a b : ℕ} (ap : 0<a) (hb : 1<b) (cop : a.Coprime b)
    (shift : a*b ∣ σ 1 (a*b)+1) :
    b.minFac ≤ (2*(a*b).divisors.card^2)*a := by
  let s := σ 1 a
  let t := ∑ d ∈ b.properDivisors, d
  have tp : 1≤t := Finset.single_le_sum (f:=id) (fun _ _ ↦ Nat.zero_le _)
    (Nat.one_mem_properDivisors_iff_one_lt.mpr hb)
  have sp : 1≤ s := by
    dsimp [s]
    rw [ArithmeticFunction.sigma_one_apply]
    exact Finset.single_le_sum (f:=id) (fun _ _ ↦ Nat.zero_le _) (Nat.one_mem_divisors.mpr ap.ne')
  obtain ⟨k,hk⟩ := shift
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime cop,
      ArithmeticFunction.sigma_one_apply b,Nat.sum_divisors_eq_sum_properDivisors_add_self] at hk
  change s*(t+b)+1=a*b*k at hk
  have below : s<k*a := by
    by_contra! le
    nlinarith only [Nat.mul_le_mul_right b le,hk,Nat.zero_le (s*t)]
  have bnd : b≤2*(s*t) := by
    have step := Nat.mul_le_mul_right b (show s+1≤k*a from below)
    nlinarith only [step,hk,Nat.mul_le_mul sp tp]
  have pos : 0<a*b := Nat.mul_pos ap (by omega)
  have sal := sigma_budget pos (dvd_mul_right a b)
  have cb : b.properDivisors.card ≤ (a*b).divisors.card := by
    apply card_le_card
    exact Nat.properDivisors_subset_divisors.trans (Nat.divisors_subset_of_dvd pos.ne' (dvd_mul_left ..))
  have w := QuasiperfectNumbers.DivisorSpacing.weighted_proper_sum b
  change b.minFac*t ≤ b.properDivisors.card*b at w
  have scaled := Nat.mul_le_mul_left b.minFac bnd
  have weighted := Nat.mul_le_mul_left (2*s) w
  have first : b.minFac ≤ 2*s*b.properDivisors.card := by
    apply Nat.le_of_mul_le_mul_right (show b.minFac*b ≤ (2*s*b.properDivisors.card)*b by
      nlinarith only [scaled,weighted]) (by omega)
  exact first.trans (by
    have bound := Nat.mul_le_mul (show s≤a*(a*b).divisors.card from sal) cb
    nlinarith only [bound])

end AlmostPerfectNumbers.NegativeShift

#print axioms AlmostPerfectNumbers.NegativeShift.original_in_class
#print axioms AlmostPerfectNumbers.NegativeShift.quotient_bound
#print axioms AlmostPerfectNumbers.NegativeShift.prime_spacing
