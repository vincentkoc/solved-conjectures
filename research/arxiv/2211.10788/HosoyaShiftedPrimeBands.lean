import HosoyaShiftedPrimeIncidences
import HosoyaPrimeInputRankMass

/-! Separate estimates for primes below the distribution level and for
the intermediate range, uniform in the Hosoya offset. -/
namespace Arxiv.«2211.10788».ShiftedPrimeTails
open Finset Filter Real PolynomialEscape PolynomialEscape.PrimeInputs IndexDivisors
open CunninghamChain.PrimeSeedSieve ElliottHalberstamConjecture
noncomputable section

def rankTail (K : ℕ) : ℝ := (2*exp 4)*(40*(2+log K)/K)

theorem small_incidence : ∀ᶠ K : ℕ in atTop,∀ (x c r d y : ℕ) (S : Finset ℕ),0<d →
    (∀ q∈S,q.Prime ∧ K^2≤q ∧ q<y) →
    ∑ q∈S,((seedHits x c r d q).card:ℝ) ≤ ((d:ℝ)+1)*
      (x.primeCounting*rankTail K+(∑ m∈Icc 1 (y*y),E x m)+y) := by
  filter_upwards [reciprocal_totient_tail,eventually_ge_atTop 6] with K mass kbig
  intro x c r d y S dp spec
  have high : 5<K^2 := by nlinarith
  have eb := error_budget x y S (fun q hq => ⟨(spec q hq).1,by have := (spec q hq).2.1;omega,(spec q hq).2.2⟩)
  have mb := mass S (fun q hq => ⟨(spec q hq).1,(spec q hq).2.1⟩)
  have cb : (S.card:ℝ)≤y := by exact_mod_cast (card_le_card (t:=range y) (fun q hq => mem_range.mpr (spec q hq).2.2)).trans_eq (card_range y)
  calc
    _ ≤ ∑ q∈S,((d:ℝ)+1)*(x.primeCounting/((modulus q).totient:ℝ)+E x (modulus q)+1) :=
      sum_le_sum fun q hq => progression_bound x c r d q (spec q hq).1 (by have := (spec q hq).2.1;omega) dp
    _ = ((d:ℝ)+1)*(x.primeCounting*(∑ q∈S,1/((modulus q).totient:ℝ))+(∑ q∈S,E x (modulus q))+S.card) := by
      simp only [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one]
      simp [mul_sum,div_eq_mul_inv]
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (add_le_add (mul_le_mul_of_nonneg_left mb (by positivity)) eb) cb) (by positivity)

theorem middle_incidence (x c r d t P : ℕ) (S : Finset ℕ) (dp : 0<d) (big : 64≤t)
    (spec : ∀ q∈S,q.Prime ∧ t^2≤q ∧ q≤P) :
    ∑ q∈S,((seedHits x c r d q).card:ℝ) ≤ (d:ℝ)*(x+1)*(13/(6*t))+((P:ℝ)+1) := by
  have high : 5<t^2 := by nlinarith
  have cb : S.card≤P+1 := (card_le_card (t:=range (P+1)) (fun q hq => mem_range.mpr (Nat.lt_succ_of_le (spec q hq).2.2))).trans_eq (card_range _)
  have mb := reciprocal_rank_tail big S (fun q hq => ⟨(spec q hq).1,(spec q hq).2.1⟩)
  calc
    _ ≤ ∑ q∈S,((d:ℝ)*(x+1)*rankWeight q+1) := sum_le_sum fun q hq =>
      integer_bound x c r d q (spec q hq).1 (by have := (spec q hq).2.1;omega) dp
    _ = (d:ℝ)*(x+1)*(∑ q∈S,rankWeight q)+S.card := by simp [sum_add_distrib,←mul_sum]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left mb (by positivity)) (by exact_mod_cast cb)

#print axioms small_incidence
#print axioms middle_incidence
end
end Arxiv.«2211.10788».ShiftedPrimeTails
