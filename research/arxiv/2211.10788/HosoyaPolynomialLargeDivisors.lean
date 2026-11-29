import Mathlib

/-! Polynomial growth bounds the number of prime divisors larger than the
length of the sampled interval, uniformly over that interval. -/
namespace Arxiv.«2211.10788».PolynomialEscape
open Finset Polynomial

theorem polynomial_size (f : ℤ[X]) : ∃ C : ℕ, ∀ X n : ℕ, 2≤X → n<X →
    (f.eval (n:ℤ)).natAbs ≤ X^C := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
    obtain ⟨c,hc⟩ := hf
    obtain ⟨e,he⟩ := hg
    refine ⟨max c e+1,?_⟩
    intro X n xp low
    have cp := (hc X n xp low).trans (Nat.pow_le_pow_right (by omega : 0<X) (le_max_left c e))
    have ep := (he X n xp low).trans (Nat.pow_le_pow_right (by omega : 0<X) (le_max_right c e))
    rw [eval_add,pow_succ]
    exact (Int.natAbs_add_le ..).trans ((Nat.add_le_add cp ep).trans
      (by simpa [Nat.mul_two] using Nat.mul_le_mul_left (X^max c e) xp))
  | monomial i a =>
    refine ⟨a.natAbs+i,?_⟩
    intro X n xp low
    have coeff : a.natAbs ≤ X^a.natAbs :=
      (a.natAbs.lt_two_pow_self.le).trans (Nat.pow_le_pow_left xp _)
    simpa [eval_monomial,Int.natAbs_mul,pow_add] using Nat.mul_le_mul coeff (Nat.pow_le_pow_left low.le i)

theorem large_divisors (f : ℤ[X]) : ∃ C : ℕ, ∀ X n : ℕ, 2≤X → n<X →
    (((f.eval (n:ℤ)).natAbs.primeFactors).filter (X<·)).card ≤ C := by
  obtain ⟨C,growth⟩ := polynomial_size f
  refine ⟨C,?_⟩
  intro X n xp low
  let z := (f.eval (n:ℤ)).natAbs
  let S := z.primeFactors.filter (X<·)
  change S.card≤C
  by_cases hz : z=0
  · simp [S,hz]
  have bound : X^S.card ≤ ∏ p∈S,p := by
    simpa using (prod_le_prod' (s:=S) (f:=fun _ => X) (g:=id) fun p hp => (mem_filter.mp hp).2.le)
  have dv : (∏ p∈S,p) ∣ z := (Finset.prod_dvd_prod_of_subset _ _ _ (filter_subset ..)).trans z.prod_primeFactors_dvd
  exact (pow_le_pow_iff_right₀ (by omega : 1<X)).mp (bound.trans ((Nat.le_of_dvd (Nat.pos_of_ne_zero hz) dv).trans
    (growth X n xp low)))

#print axioms polynomial_size
#print axioms large_divisors
end Arxiv.«2211.10788».PolynomialEscape
