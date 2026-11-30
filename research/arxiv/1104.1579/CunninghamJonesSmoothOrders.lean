import Mathlib.NumberTheory.Multiplicity
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import Mathlib.Tactic

/-! Uniform control of binary multiplicative orders on prescribed prime supports. -/
namespace CunninghamChain.JonesFactorCounting
open Finset
open scoped Classical

theorem smooth_return_dvd {s r d : ℕ} (hs : 0<s) (hr : 0<r) (hd : 0<d) (odd : Odd d)
    (cover : ∀ p∈d.primeFactors,p∣2^s-1) (ret : 2^r ≡ 1 [MOD d]) :
    d∣(2^s-1)*r := by
  have base : 1<2^s := Nat.one_lt_pow hs.ne' (by decide)
  have big : 1<(2^s)^r := Nat.one_lt_pow hr.ne' base
  have B : 2^s-1≠0 := by omega
  have H : (2^s)^r-1≠0 := by omega
  have div : d∣(2^s)^r-1 := by
    apply Nat.ModEq.dvd'
    have h := (ret.pow s).symm
    simpa [←pow_mul,Nat.mul_comm] using h
  apply (Nat.factorization_le_iff_dvd hd.ne' (Nat.mul_ne_zero B hr.ne')).mp
  intro p
  by_cases h : p∈d.primeFactors
  · obtain ⟨prime,pd,_⟩ := Nat.mem_primeFactors.mp h
    let : Fact p.Prime := ⟨prime⟩
    have po := odd.of_dvd_nat pd
    have notTwo : p≠2 := fun eq => by subst p;exact (by decide : ¬Odd 2) po
    have free : ¬p∣2^s := fun pq => notTwo ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp (prime.dvd_of_dvd_pow pq))
    have v := (Nat.factorization_le_iff_dvd hd.ne' H).mpr div p
    rw [Nat.factorization_def _ prime,Nat.factorization_def _ prime] at v
    have lte := padicValNat.pow_sub_pow po base (cover p h) free hr.ne'
    simp only [one_pow] at lte
    rw [lte] at v
    simpa only [Nat.factorization_mul B hr.ne',Finsupp.add_apply,Nat.factorization_def _ prime] using v
  · have zero : d.factorization p=0 := by
      apply Finsupp.notMem_support_iff.mp
      exact h
    simp [zero]

#print axioms smooth_return_dvd
end CunninghamChain.JonesFactorCounting
