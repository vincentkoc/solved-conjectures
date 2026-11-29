import HosoyaPrimeInputAPCounts
import HosoyaPrimeInputPeriod
import HosoyaPolynomialSharedPrimeMean

/-! A finite prime-input sieve. Large divisors are paid for by the
sampled height; each small rank modulus consumes one discrepancy term. -/
namespace Arxiv.«2211.10788».PolynomialEscape.PrimeInputs
open Finset Polynomial ElliottHalberstamConjecture CunninghamChain.PrimeSeedSieve
open CunninghamChain.PrivateFactors IndexDivisors

private theorem large_count {z y A : ℕ} (hy : 1<y) (height : z≤y^A) :
    (z.primeFactors.filter (y≤·)).card≤A := by
  let S := z.primeFactors.filter (y≤·)
  by_cases zero : z=0
  · simp [zero]
  have lo : y^S.card ≤ ∏ q∈S,q := by
    simpa using prod_le_prod' (s:=S) (f:=fun _ => y) (g:=id) fun q hq => (mem_filter.mp hq).2
  have dv : (∏ q∈S,q) ∣ z := (prod_dvd_prod_of_subset _ _ _ (filter_subset ..)).trans z.prod_primeFactors_dvd
  exact (pow_le_pow_iff_right₀ hy).mp (lo.trans ((Nat.le_of_dvd (Nat.pos_of_ne_zero zero) dv).trans height))

theorem finite_mean (f : ℤ[X]) (x y B A D r d : ℕ) (hy : 1<y) (yx : y≤x)
    (big : 5<B) (dp : 0<d) (degree : f.natDegree≤D)
    (good : ∀ q : ℕ,q.Prime → B≤q → f.map (Int.castRingHom (ZMod q))≠0)
    (height : ∀ p∈x.primesLE,(f.eval (p:ℤ)).natAbs≤y^A)
    (L : ℝ) (mass : ∀ S : Finset ℕ,(∀ q∈S,q.Prime ∧ B≤q) →
      ∑ q∈S,1/((modulus q).totient:ℝ) ≤ L)
    (err : ∑ m∈Icc 1 (y*y),E x m ≤ x.primeCounting) :
    ∑ p∈x.primesLE,((sharedPrimes f r d p).card:ℝ) ≤
      ((B:ℝ)+A+D*((d:ℝ)+1)*(L+2))*x.primeCounting := by
  classical
  let S := x.primesLE.filter fun q => B≤q ∧ q<y
  let hit (p q : ℕ) := (q:ℤ)∣f.eval (p:ℤ) ∧ q∣lucasFibonacciSum (r+d*p)
  let T (p : ℕ) := S.filter (hit p)
  have point (p : ℕ) (hp : p∈x.primesLE) : (sharedPrimes f r d p).card ≤ B+A+(T p).card := by
    let large := (f.eval (p:ℤ)).natAbs.primeFactors.filter (y≤·)
    have sub : sharedPrimes f r d p ⊆ (range B ∪ large) ∪ T p := by
      intro q hq
      obtain ⟨mem,hu⟩ := mem_filter.mp hq
      obtain ⟨qp,dv,_⟩ := Nat.mem_primeFactors.mp mem
      by_cases small : q<B
      · exact mem_union_left _ (mem_union_left _ (mem_range.mpr small))
      by_cases high : y≤q
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem,high⟩))
      exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr
        ⟨Nat.mem_primesLE.mpr ⟨by omega,qp⟩,by omega,by omega⟩,Int.natCast_dvd.mpr dv,hu⟩)
    have high := large_count hy (height p hp)
    exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_right
      ((card_union_le ..).trans (by simpa using Nat.add_le_add_left high B)) _))
  have spec (q : ℕ) (h : q∈S) : q.Prime ∧ B≤q ∧ q<y :=
    ⟨(Nat.mem_primesLE.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩
  have m := mass S (fun q h => ⟨(spec q h).1,(spec q h).2.1⟩)
  have e := (error_budget x y S (fun q h => ⟨(spec q h).1,by have := (spec q h).2.1;omega,(spec q h).2.2⟩)).trans err
  have c : (S.card:ℝ) ≤ x.primeCounting := by
    exact_mod_cast (card_le_card (filter_subset ..)).trans_eq (Nat.primesLE_card_eq_primeCounting x)
  let U : ℝ := D*((d:ℝ)+1)
  have up : 0≤U := by dsimp [U];positivity
  have total : ∑ p∈x.primesLE,((T p).card:ℝ) ≤ U*(L+2)*x.primeCounting := by
    have sw : ∑ p∈x.primesLE,(T p).card=∑ q∈S,(x.primesLE.filter fun p => hit p q).card := by
      simp only [T,card_eq_sum_ones,sum_filter]
      rw [sum_comm]
    have sw' : ∑ p∈x.primesLE,((T p).card:ℝ)=∑ q∈S,((x.primesLE.filter fun p => hit p q).card:ℝ) := by exact_mod_cast sw
    rw [sw']
    calc
      _ ≤ ∑ q∈S,U*(x.primeCounting*(1/((modulus q).totient:ℝ))+E x (modulus q)+1) := by
        apply sum_le_sum
        intro q hq
        obtain ⟨qp,lo,_⟩ := spec q hq
        have per := period_count f qp (by omega) (good q qp lo) r d dp
        have card : ((jointHits f r d q (modulus q)).card:ℝ)≤U :=
          per.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast degree) (by positivity))
        have pos := E_nonneg x (modulus q) (Nat.mul_pos qp.pos (returnRank_spec qp).1)
        apply (count_joint f x r d q qp).trans
        rw [mul_one_div]
        exact mul_le_mul_of_nonneg_right card (by positivity)
      _ = U*(x.primeCounting*(∑ q∈S,1/((modulus q).totient:ℝ))+(∑ q∈S,E x (modulus q))+S.card) := by
        rw [←mul_sum,sum_add_distrib,sum_add_distrib,←mul_sum];simp
      _ ≤ U*(x.primeCounting*L+x.primeCounting+x.primeCounting) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add (mul_le_mul_of_nonneg_left m (by positivity)) e) c) up
      _ = _ := by ring
  calc
    _ ≤ ∑ p∈x.primesLE,(((B:ℝ)+A)+(T p).card) := sum_le_sum fun p h => by exact_mod_cast point p h
    _ = x.primeCounting*((B:ℝ)+A)+(∑ p∈x.primesLE,((T p).card:ℝ)) := by
      rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.primesLE_card_eq_primeCounting]
    _ ≤ _ := by dsimp [U] at total;linarith

#print axioms finite_mean
end Arxiv.«2211.10788».PolynomialEscape.PrimeInputs
