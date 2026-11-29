import HosoyaShiftedGcdTruncation
import HosoyaRoughCofactorResidues

/-! On a return modulus padded for the target gcd, every mismatch
outside a finite sieve has a large common prime. -/
namespace Arxiv.«2211.10788».PrimeGcdAtoms
open Finset ShiftedGcdLaw ShiftedPrimeTails IndexDivisors
noncomputable section

theorem closed_period {A : ℕ} (ret : A∣Nat.fib A) (c r d : ℕ) :
    Function.Periodic (clipped A c r d) A := by
  intro n
  have shift := ret.trans (Nat.fib_dvd _ _ (dvd_mul_left A d))
  have iff (m : ℕ) : m∣clipped A c r d (n+A) ↔ m∣clipped A c r d n := by
    simp only [clipped,value,Nat.dvd_gcd_iff]
    apply and_congr_right
    intro dv
    rw [show n+A+c=n+c+A by omega,show r+d*(n+c+A)=(r+d*(n+c))+d*A by ring,
      lucasFibonacciSum_dvd_shift_iff (dv.trans shift),←Nat.dvd_add_iff_left dv]
  exact Nat.dvd_antisymm ((iff _).mp (dvd_refl _)) ((iff _).mpr (dvd_refl _))

theorem padded_prime {A k q : ℕ} (pad : k^2∣A) (qp : q.Prime) (aq : q∣A) : k*q∣A := by
  by_cases kd : q∣k
  · exact (pow_two k ▸ Nat.mul_dvd_mul_left k kd).trans pad
  · exact (qp.coprime_iff_not_dvd.mpr kd).symm.mul_dvd_of_dvd_of_dvd
      ((dvd_pow_self k (by decide : (2:ℕ)≠0)).trans pad) aq

theorem rough_mismatch {A k p B c r d : ℕ} (pad : k^2∣A) (kp : 0<k) (pp : p.Prime)
    (hit : clipped A c r d p=k) (sieve : (p+c).Coprime (roughProduct A B))
    (bad : value c r d p≠k) :
    ∃ q∈commonPrimes c r d p, B≤q := by
  have dv : k∣value c r d p := hit ▸ Nat.gcd_dvd_right A _
  obtain ⟨n,eq⟩ := dv
  have ne : n≠1 := by rintro rfl;simp_all
  obtain ⟨q,pr,qn⟩ := Nat.exists_prime_and_dvd ne
  have mul : k*q∣value c r d p := eq ▸ Nat.mul_dvd_mul_left k qn
  have qv := (dvd_mul_left q k).trans mul
  obtain ⟨left,right⟩ := Nat.dvd_gcd_iff.mp qv
  refine ⟨q,(common_iff pp pr).mpr ⟨left,right⟩,?_⟩
  by_contra! low
  rcases small_prime_dvd_rough pr low.le with qa|qs
  · have into := Nat.dvd_gcd (padded_prime pad pr qa) mul
    change k*q∣clipped A c r d p at into
    rw [hit] at into
    have := Nat.le_of_dvd kp into
    nlinarith [pr.two_le]
  · exact pr.not_dvd_one (sieve.gcd_eq_one ▸ Nat.dvd_gcd left qs)

#print axioms closed_period
#print axioms padded_prime
#print axioms rough_mismatch
end
end Arxiv.«2211.10788».PrimeGcdAtoms
