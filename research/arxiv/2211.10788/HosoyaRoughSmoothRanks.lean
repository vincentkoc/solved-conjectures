import HosoyaRoughRankSieveScale
import HosoyaShiftedPrimeMultiple

/-! Absorb all small prime powers in a return rank while keeping the step divisible by 24. -/
namespace Arxiv.«2211.10788».NeighborRoughGaps
open Finset

def returnStep (Y R : ℕ) : ℕ := 24*RoughReturns.smoothPart Y R

theorem return_step_pos (Y R : ℕ) : 0<returnStep Y R := by
  apply Nat.mul_pos (by decide)
  exact prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primesLE hp).pos _

theorem prime_not_dvd_return_step {q Y R : ℕ} (hq : q.Prime) (large : R<q) (three : 3≤R) :
    ¬q∣returnStep Y R := by
  intro div
  rcases hq.dvd_mul.mp div with d|d
  · have mem := Nat.mem_primeFactors.mpr ⟨hq,d,by decide⟩
    rw [show (24:ℕ).primeFactors={2,3} by decide +kernel] at mem
    simp only [mem_insert,mem_singleton] at mem
    omega
  · obtain ⟨p,mem,dv⟩ := (hq.prime.dvd_finsetProd_iff _).mp d
    have eq := (Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primesLE mem)).mp
      (hq.dvd_of_dvd_pow dv)
    have := Nat.le_of_mem_primesLE mem
    omega

/-- Every absent rank up to the cutoff has a prime factor above the radius that can
serve as a modulus on the return progression. -/
theorem large_prime_of_missing_rank {Y R r : ℕ} (three : 3≤R) (hr : 0<r) (bound : r≤Y)
    (miss : ¬r∣returnStep Y R) : ∃ q∈rankPrimes R Y, q∣r ∧ ¬q∣returnStep Y R := by
  classical
  by_contra no
  apply miss
  apply (Nat.dvd_iff_prime_pow_dvd_dvd ..).mpr
  intro q e hq dp
  by_cases e0 : e=0
  · simp [e0]
  have qr : q∣r := (dvd_pow_self q e0).trans dp
  have lim := (Nat.le_of_dvd hr dp).trans bound
  by_cases small : q≤R
  · have mem := Nat.mem_primesLE.mpr ⟨small,hq⟩
    have ex := (Nat.le_log_iff_pow_le hq.one_lt (by omega : Y≠0)).mpr lim
    exact dvd_mul_of_dvd_right ((pow_dvd_pow q ex).trans (dvd_prod_of_mem (fun p : ℕ => p^(Nat.log p Y)) mem)) _
  · have qle := (Nat.le_of_dvd hr qr).trans bound
    have mem : q∈rankPrimes R Y := mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,qle⟩,hq⟩
    exact False.elim (no ⟨q,mem,qr,prime_not_dvd_return_step hq (by omega) three⟩)

#print axioms return_step_pos
#print axioms prime_not_dvd_return_step
#print axioms large_prime_of_missing_rank
end Arxiv.«2211.10788».NeighborRoughGaps
