import ThetaPrimitiveOddCount
import ThetaPrimitiveCountProduct

/-! Primitive-character population relative to the square of the totient. -/
namespace Arxiv.«2501.03234».ThetaExactPrimitivePopulation
open Finset ArithmeticFunction ThetaPrimitiveConductorCount ThetaPrimitiveMomentLower
noncomputable section

def localFactor (q p : ℕ) : ℝ := if q.factorization p=1 then factor p else 1

theorem local_eq {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (p:ℝ)^(k+1)*prim (p^(k+1))=(if k=0 then factor p else 1)*((p^(k+1)).totient:ℝ)^2 := by
  rw [prime_power hp,Nat.totient_prime_pow_succ hp]
  push_cast [Nat.cast_sub hp.one_le]
  have hne : (p:ℝ)-1≠0 := by have := (Nat.one_lt_cast.mpr hp.one_lt : (1:ℝ) < p);linarith
  cases k with
  | zero =>
    simp [factor];field_simp;ring
  | succ k =>
    rw [Nat.totient_prime_pow_succ hp]
    push_cast [Nat.cast_sub hp.one_le]
    simp only [Nat.succ_ne_zero,if_false,one_mul,pow_succ];ring

theorem exact_product {q : ℕ} (hq : 0 < q) :
    (q:ℝ)*prim q=(∏ p∈q.primeFactors,localFactor q p)*(q.totient:ℝ)^2 := by
  let f := fun p : ℕ => p^(q.factorization p)
  have h₁ : ∏ p∈q.primeFactors,(f p:ℝ)=(q:ℝ) := by exact_mod_cast (Nat.prod_primeFactors_pow_factorization hq.ne').symm
  have h₂ : ∏ p∈q.primeFactors,((f p).totient:ℝ)=(q.totient:ℝ) :=
    (phi_mult.multiplicative_factorization phi hq.ne').symm
  have h₃ : ∏ p∈q.primeFactors,prim (f p)=prim q := (prim_mult.multiplicative_factorization prim hq.ne').symm
  have h (p : ℕ) (hp : p∈q.primeFactors) : (f p:ℝ)*prim (f p)=localFactor q p*((f p).totient:ℝ)^2 := by
    have hmem : p∈q.factorization.support := by rwa [Nat.support_factorization]
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
    simpa only [f,localFactor,hk,Nat.cast_pow,Nat.succ_eq_add_one,Nat.add_eq_right] using
      local_eq (Nat.prime_of_mem_primeFactors hp) k
  have H := prod_congr rfl h
  rwa [prod_mul_distrib,h₁,h₃,prod_mul_distrib,prod_pow,h₂] at H

theorem upper {q : ℕ} (ho : Odd q) : (q:ℝ)*prim q≤(q.totient:ℝ)^2 := by
  rw [exact_product ho.pos]
  apply mul_le_of_le_one_left (sq_nonneg _)
  apply prod_le_one
  · intro p hp
    by_cases e : q.factorization p=1
    · have pr := Nat.prime_of_mem_primeFactors hp
      have hn : p≠2 := by rintro rfl;exact ho.not_two_dvd_nat (Nat.dvd_of_mem_primeFactors hp)
      simpa [localFactor,e] using (factor_bounds (by have := pr.two_le;omega : 3≤p)).1
    · simp [localFactor,e]
  · intro p hp;unfold localFactor factor;split_ifs <;> linarith [one_div_nonneg.mpr (sq_nonneg ((p:ℝ)-1))]

theorem good_upper {q : ℕ} [NeZero q] (ho : Odd q) :
    (q:ℝ)*(good q).card≤(q.totient:ℝ)^2 := by
  have h := ThetaPrimitiveOddCount.exact_count ho
  have hμ := ArithmeticFunction.abs_moebius_le_one (n:=q)
  by_cases he : (good q).card=0
  · simp [he,sq_nonneg]
  · have ha : (1:ℝ)≤(good q).card := by exact_mod_cast Nat.pos_of_ne_zero he
    have hb : (-1:ℝ)≤(ArithmeticFunction.moebius q:ℤ) := by exact_mod_cast (abs_le.mp hμ).1
    exact (mul_le_mul_of_nonneg_left (by linarith : ((good q).card:ℝ)≤prim q) (Nat.cast_nonneg q)).trans (upper ho)

#print axioms exact_product
#print axioms good_upper
end
end Arxiv.«2501.03234».ThetaExactPrimitivePopulation
