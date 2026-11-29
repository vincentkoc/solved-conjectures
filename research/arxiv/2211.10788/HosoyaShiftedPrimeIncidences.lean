import HosoyaShiftedLargeIncidence
import HosoyaPrimeInputFiniteSieve

/-! Counts for one base and for finite sets of bases at shifted primes.
The prime-input bound uses the rank modulus; the all-index bound pays
one rounding error per prime. -/
namespace Arxiv.«2211.10788».ShiftedPrimeTails
open Finset Polynomial PolynomialEscape PolynomialEscape.PrimeInputs IndexDivisors
open CunninghamChain.PrimeSeedSieve ElliottHalberstamConjecture
noncomputable section

def seedHits (x c r d q : ℕ) := x.primesLE.filter fun p => q∣p+c ∧ q∣lucasFibonacciSum (r+d*(p+c))

def shiftPolynomial (c : ℕ) : ℤ[X] := X+C (c:ℤ)

private theorem poly_hit (c r d q p : ℕ) :
    (q∣p+c ∧ q∣lucasFibonacciSum (r+d*(p+c))) ↔
    ((q:ℤ)∣(shiftPolynomial c).eval (p:ℤ) ∧ q∣lucasFibonacciSum ((r+d*c)+d*p)) := by
  rw [show r+d*(p+c)=(r+d*c)+d*p by ring]
  simp only [shiftPolynomial,eval_add,eval_X,eval_C,←Nat.cast_add,Int.natCast_dvd_natCast]

theorem progression_bound (x c r d q : ℕ) (qp : q.Prime) (away : q≠5) (dp : 0<d) :
    ((seedHits x c r d q).card:ℝ) ≤ ((d:ℝ)+1)*(x.primeCounting/((modulus q).totient:ℝ)+E x (modulus q)+1) := by
  let _ : Fact q.Prime := ⟨qp⟩
  let f := shiftPolynomial c
  have per := period_count f qp away (by simpa only [f,shiftPolynomial,Polynomial.map_add,map_X,map_C] using
    (X_add_C_ne_zero ((Int.castRingHom (ZMod q)) (c:ℤ)))) (r+d*c) d dp
  simp only [f,shiftPolynomial,natDegree_X_add_C,Nat.cast_one,one_mul] at per
  have cnt := count_joint f x (r+d*c) d q qp
  simp only [seedHits,poly_hit]
  have e := E_nonneg x (modulus q) (Nat.mul_pos qp.pos (returnRank_spec qp).1)
  exact cnt.trans (mul_le_mul_of_nonneg_right per (by positivity))

theorem integer_bound (x c r d q : ℕ) (qp : q.Prime) (away : q≠5) (dp : 0<d) :
    ((seedHits x c r d q).card:ℝ) ≤ (d:ℝ)*(x+1)*rankWeight q+1 := by
  let f := shiftPolynomial c
  have sub : seedHits x c r d q ⊆ jointHits f (r+d*c) d q (x+1) := by
    intro p hp
    obtain ⟨px,h⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (by have := (Nat.mem_primesLE.mp px).1;omega),(poly_hit ..).mp h⟩
  have bound := joint_hits_bound (f:=f) (X_add_C_ne_zero _) qp away
    (by simpa only [f,shiftPolynomial,leadingCoeff_X_add_C,Int.natAbs_one] using qp.one_lt) (r+d*c) d (x+1) dp
  simp only [f,shiftPolynomial,natDegree_X_add_C,Nat.cast_one,one_mul,Nat.cast_add] at bound
  exact (Nat.cast_le.mpr (card_le_card sub)).trans (by simpa only [f,shiftPolynomial,Nat.cast_one] using bound)

theorem common_iff {c r d p q : ℕ} (pp : p.Prime) (qp : q.Prime) :
    q∈commonPrimes c r d p ↔ q∣p+c ∧ q∣lucasFibonacciSum (r+d*(p+c)) := by
  have nz : p+c≠0 := by have := pp.pos;omega
  simp only [commonPrimes,mem_filter,Nat.mem_primeFactors]
  tauto

theorem count_exchange (S : Finset ℕ) (x c r d : ℕ) (pr : ∀ q∈S,q.Prime) :
    ∑ p∈x.primesLE,(((commonPrimes c r d p)∩S).card:ℝ)=∑ q∈S,((seedHits x c r d q).card:ℝ) := by
  classical
  have eq : (∑ p∈x.primesLE,((commonPrimes c r d p)∩S).card)=∑ q∈S,(seedHits x c r d q).card := by
    classical
    have card (p : ℕ) : ((commonPrimes c r d p)∩S).card=∑ q∈S,if q∈commonPrimes c r d p then 1 else 0 := by
      have e : (commonPrimes c r d p)∩S=S.filter (·∈commonPrimes c r d p) := by ext q;simp [and_comm]
      rw [e,sum_boole];rfl
    simp only [card,seedHits,card_eq_sum_ones,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro q hq
    apply sum_congr rfl
    intro p hp
    simp only [common_iff (Nat.mem_primesLE.mp hp).2 (pr q hq)]
  exact_mod_cast eq

#print axioms progression_bound
#print axioms integer_bound
#print axioms count_exchange
end
end Arxiv.«2211.10788».ShiftedPrimeTails
