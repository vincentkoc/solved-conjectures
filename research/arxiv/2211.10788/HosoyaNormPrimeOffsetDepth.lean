import HosoyaNormOffsetDetection
import HosoyaDecimatedDivisorCriterion
import HosoyaCompleteTargetFibres

/-! At a prime that divides the recurrence, one complete progression
fibre detects divisibility of the torus size by the test modulus. -/
namespace Arxiv.«2211.10788».NormEuler
open OddHosoyaAction ProgressionDensities IndexDivisors HosoyaCoindexFibres
open DicksonDivisors JointCoindexLaw AlmostPrimeSupport Erdos478.FrobeniusCounts
open scoped Classical
noncomputable section

theorem hit_offset_bank {p n : ℕ} [Fact p.Prime] (big : 11<p) (pos : 0<n)
    (hit : ∃ s,p∣lucasFibonacciSum s) :
    (∃ r : Fin n,projectiveCount n r.val p=n) ↔ n∣groupSize p := by
  have formula (r : ℕ) := upperProjectiveRootCount_ordinary (p:=p) (by omega) (by omega) r n pos
  dsimp only at formula
  simp_rw [←torus_size big] at formula
  constructor
  · rintro ⟨r,h⟩
    rw [projectiveCount_eq,formula] at h
    split at h
    · exact h ▸ Nat.gcd_dvd_left (groupSize p) n
    · omega
  · intro divisor
    obtain ⟨s,hs⟩ := hit
    let r : Fin n := ⟨s%n,Nat.mod_lt _ pos⟩
    have hh : ∃ k,p∣lucasFibonacciSum (r.val+n*k) := ⟨s/n,by simpa [r,Nat.mod_add_div] using hs⟩
    rw [prime_dvd_lucasFibonacciSum_on_progression_iff,if_neg (by omega : p≠5)] at hh
    have sr : fibonacciStepRank p n∣groupSize p/n := by
      apply (fibonacciStepRank_dvd_iff ..).mpr
      rw [Nat.mul_div_cancel' divisor]
      have z := (fibonacciStepRank_dvd_iff p 1 (groupSize p)).mp (order_divisors big).2
      simpa using z
    obtain ⟨k,hk⟩ := sr
    have div : p∣progressionPowerCoefficient r.val (groupSize p/n) := by
      rw [hk]
      unfold progressionPowerCoefficient at hh ⊢
      rw [pow_mul]
      exact hh.2.trans (im_dvd_power _ _)
    refine ⟨r,?_⟩
    rw [projectiveCount_eq,formula,Nat.gcd_eq_right divisor,if_pos ((coefficient_zero_iff ..).mpr div)]

theorem prime_offset_model {p : ℕ} [Fact p.Prime] (r : ℕ) {n : ℕ} (pos : 0<n)
    (good : ¬p∣lucasFibonacciSum r) :
    primeRoots (progressionModel r n) p=projectiveCount n r p := by
  rw [normalize_prime_count r pos good,projectiveCount,if_neg good,add_zero]

theorem half_order_at_depth {p j : ℕ} [Fact p.Prime] (big : 11<p)
    (lo : 2^j∣targetIndex p) (hi : ¬2^(j+1)∣targetIndex p) :
    2^(j+2)∣groupSize p ↔ 4∣targetOrder p := by
  have prod : targetIndex p*targetOrder p=groupSize p := Nat.div_mul_cancel (order_divisors big).1
  obtain ⟨s,hs⟩ := lo
  have odd : Nat.Coprime 4 s := by
    have n2 : ¬2∣s := fun dv => hi (by rw [hs,pow_succ];exact Nat.mul_dvd_mul_left _ dv)
    exact (Nat.prime_two.coprime_iff_not_dvd.mpr n2).pow_left 2
  rw [←prod,hs,pow_add,show (2:ℕ)^2=4 by decide,mul_assoc,Nat.mul_dvd_mul_iff_left (by positivity : 0<2^j)]
  exact odd.dvd_mul_left

#print axioms hit_offset_bank
#print axioms half_order_at_depth
end
end Arxiv.«2211.10788».NormEuler
