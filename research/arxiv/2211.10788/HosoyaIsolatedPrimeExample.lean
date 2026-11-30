import HosoyaIsolatedDivisorIndices

/-! A prime divisor occurring at exactly one prime index. -/
namespace Arxiv.«2211.10788».AlmostPrimeSupport

private lemma rank_463_multiple : 29 ∣ fibonacciStepRank 463 1 := by
  let z := fibonacciStepRank 463 1
  have dv : z ∣ 464 := (fibonacciStepRank_dvd_iff ..).mpr (by simpa only [one_mul] using (show 463 ∣ Nat.fib 464 by norm_num))
  have no : ¬z ∣ 16 := by
    rw [fibonacciStepRank_dvd_iff]
    decide
  have cross : Nat.Prime 29 := by decide
  by_contra h
  have cop := cross.coprime_iff_not_dvd.mpr h
  exact no (cop.symm.dvd_of_dvd_mul_right (show z ∣ 16*29 from dv))

/-- Although 463 divides the upper value at 29, it divides no value at any other prime index. -/
theorem prime_463_unique (q : ℕ) (prime : q.Prime) :
    463 ∣ lucasFibonacciSum q ↔ q=29 := by
  have hit : 463 ∣ lucasFibonacciSum 29 := by decide
  have p29 : Nat.Prime 29 := by decide
  have iso := (isolated_iff hit p29.isAlmostPrime_one).mpr rank_463_multiple
  exact ⟨fun h => isolated_unique hit p29.isAlmostPrime_one iso h prime.isAlmostPrime_one,
    fun eq => eq ▸ hit⟩

#print axioms prime_463_unique
end Arxiv.«2211.10788».AlmostPrimeSupport
