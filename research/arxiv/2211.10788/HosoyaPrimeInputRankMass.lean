import HosoyaPrimeInputModuli
import CunninghamSingularSeriesGrowth

/-! Bounded reciprocal totient mass for the moduli q times the
Fibonacci rank of q. This provides the prime-input main term. -/
namespace Arxiv.«2211.10788».PolynomialEscape.PrimeInputs
open Finset Filter Real IndexDivisors

private theorem totient_ratio : ∀ᶠ m : ℕ in atTop, (m:ℝ)/m.totient ≤ (2*exp 4)*log m := by
  filter_upwards [CunninghamChain.prime_euler_product_log_bounds,eventually_ge_atTop 2] with m h hm
  have hp (p : ℕ) (pp : p.Prime) : 0<1-(p:ℝ)⁻¹ := by
    have one : 1<(p:ℝ) := by exact_mod_cast pp.one_lt
    rw [←one_div];exact sub_pos.mpr ((div_lt_one (by linarith)).mpr one)
  have small : m.primeFactors⊆m.primesLE := fun p h =>
    Nat.mem_primesLE.mpr ⟨Nat.le_of_dvd (by omega) (Nat.mem_primeFactors.mp h).2.1,(Nat.mem_primeFactors.mp h).1⟩
  have eq := congrArg (Rat.cast : ℚ→ℝ) (Nat.totient_eq_mul_prod_factors m)
  push_cast at eq
  have prod_pos := Finset.prod_pos (s:=m.primeFactors) (fun p h => hp p (Nat.mem_primeFactors.mp h).1)
  have ratio : (m:ℝ)/m.totient=∏ p∈m.primeFactors,(1-(p:ℝ)⁻¹)⁻¹ := by
    rw [eq,prod_inv_distrib]
    field_simp [prod_pos.ne',show (m:ℝ)≠0 by positivity]
  rw [ratio]
  apply le_trans _ (by simpa only [one_div] using h.2)
  refine prod_le_prod_of_subset_of_one_le small (fun p h => (inv_pos.mpr (hp p (Nat.mem_primeFactors.mp h).1)).le) ?_
  intro p pp _
  have pos := hp p (Nat.prime_of_mem_primesLE pp)
  exact (one_le_inv₀ pos).mpr (by have := inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) p);linarith)

private theorem modulus_upper {q K : ℕ} (qp : q.Prime) (hk : 64≤K) (hi : q<4*K^2) :
    log (modulus q) ≤ 6+4*log K := by
  have kp : 0<(K:ℝ) := by exact_mod_cast (show 0<K by omega)
  have rank := rank_le qp
  have Mpos : 0 < modulus q := Nat.mul_pos qp.pos (returnRank_spec qp).1
  have le : modulus q ≤ (4*K^2)^2 := by
    dsimp [modulus];rw [sq (4*K^2)];exact Nat.mul_le_mul hi.le (by omega)
  have bound : (modulus q:ℝ) ≤ ((4:ℝ)*K^2)^2 := by exact_mod_cast le
  have l := log_le_log (by exact_mod_cast Mpos : (0:ℝ) < modulus q) bound
  rw [log_pow,log_mul (by norm_num) (by positivity),log_pow] at l
  norm_num at l
  linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]

private theorem weighted_shell {K : ℕ} (hk : 64≤K) (S : Finset ℕ)
    (hs : ∀ q∈S,q.Prime ∧ K^2≤q ∧ q<4*K^2) :
    ∑ q∈S,(log (modulus q))*rankWeight q ≤ (6+4*log K)*13/(12*K) := by
  have bound := rank_shell_bound hk S hs
  have coef : 0≤6+4*log (K:ℝ) := by have := log_nonneg (show 1≤(K:ℝ) by exact_mod_cast (show 1≤K by omega));linarith
  calc
    _ ≤ ∑ q∈S,(6+4*log K)*rankWeight q := by
      refine sum_le_sum fun q hq => mul_le_mul_of_nonneg_right (modulus_upper (hs q hq).1 hk (hs q hq).2.2) ?_
      dsimp [rankWeight];positivity
    _ = _ := by rw [←mul_sum]
    _ ≤ (6+4*log K)*(13/(12*(K:ℝ))) := mul_le_mul_of_nonneg_left bound coef
    _ = _ := by ring

private theorem weighted_levels (j K : ℕ) (hk : 64≤K) (S : Finset ℕ)
    (hs : ∀ q∈S,q.Prime ∧ K^2≤q ∧ q<(2^j*K)^2) :
    ∑ q∈S,log (modulus q)*rankWeight q ≤ 40*(2+log K)/K := by
  have pos : 0<(K:ℝ) := by exact_mod_cast (by omega : 0<K)
  have lg : 0≤log (K:ℝ) := log_nonneg (by exact_mod_cast (by omega : 1≤K))
  induction j generalizing K S with
  | zero =>
    have emp : S=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨_,a,b⟩ := hs q hq
      exact (not_lt_of_ge a) (by simpa using b)
    simp [emp]
    positivity
  | succ j ih =>
    let A := S.filter fun q => q < (2*K)^2
    let B := S.filter fun q => ¬q < (2*K)^2
    have a := weighted_shell hk A (by
      intro q hq
      obtain ⟨mem,hi⟩ := mem_filter.mp hq
      exact ⟨(hs q mem).1,(hs q mem).2.1,by nlinarith⟩)
    have b := ih (2*K) (by omega) B (by
      intro q hq
      obtain ⟨mem,lo⟩ := mem_filter.mp hq
      obtain ⟨pr,_,hi⟩ := hs q mem
      refine ⟨pr,by omega,?_⟩
      simpa only [pow_succ _ j, mul_assoc] using hi) (by positivity) (by
        exact log_nonneg (by exact_mod_cast (by omega : 1≤2*K)))
    have split : (∑ q∈A,log (modulus q)*rankWeight q)+(∑ q∈B,log (modulus q)*rankWeight q)=
        ∑ q∈S,log (modulus q)*rankWeight q := sum_filter_add_sum_filter_not ..
    rw [←split]
    apply (add_le_add a b).trans
    push_cast
    rw [log_mul (by norm_num) pos.ne']
    field_simp
    nlinarith only [lg,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]

/-- The contribution from primes above K² is O((1+log K)/K), uniformly
in the finite set of primes and without any assumption on their ranks. -/
theorem reciprocal_totient_tail : ∀ᶠ K : ℕ in atTop, ∀ S : Finset ℕ,
    (∀ q∈S,q.Prime ∧ K^2≤q) →
    ∑ q∈S,1/((modulus q).totient:ℝ) ≤ (2*exp 4)*(40*(2+log K)/K) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp totient_ratio
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 64] with K hKN hk
  intro S hs
  let j := S.sup id
  have sumw := weighted_levels j K hk S (by
    intro q hq
    have le : q ≤ j := Finset.le_sup (f:=id) hq
    have a := j.lt_two_pow_self
    have b : 2^j ≤ 2^j*K := Nat.le_mul_of_pos_right _ (by omega)
    have c : 2^j*K ≤ (2^j*K)^2 := by
      rw [pow_two]
      exact Nat.le_mul_of_pos_right _ (by positivity)
    exact ⟨(hs q hq).1,(hs q hq).2,lt_of_le_of_lt le (a.trans_le (b.trans c))⟩)
  calc
    _ ≤ ∑ q∈S,(2*exp 4)*(log (modulus q)*rankWeight q) := by
      apply sum_le_sum
      intro q hq
      obtain ⟨qp,lo⟩ := hs q hq
      have qm : q ≤ modulus q := Nat.le_mul_of_pos_right q (returnRank_spec qp).1
      have km : N ≤ modulus q := ((hKN.trans (by nlinarith : K≤K^2)).trans lo).trans qm
      have mp : 0 < modulus q := qp.pos.trans_le qm
      have mr : 0 < (modulus q:ℝ) := by exact_mod_cast mp
      have w : rankWeight q = 1/(modulus q:ℝ) := by simp [rankWeight,modulus]
      rw [w]
      calc
        1 / ((modulus q).totient:ℝ) = ((modulus q:ℝ)/(modulus q).totient)*(1/(modulus q:ℝ)) := by field_simp
        _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hN _ km) (by positivity : 0≤1/(modulus q:ℝ))
    _ = _ := by rw [←mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left sumw (by positivity)

#print axioms reciprocal_totient_tail
end Arxiv.«2211.10788».PolynomialEscape.PrimeInputs
