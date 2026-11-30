import BunyakovskySmallPrimeProgression
import research.arxiv.«1104.1579».CunninghamBrunLowerSieve
import Batteries.Tactic.OpenPrivate

/-! # Polynomial values with no small prime divisors -/

open Finset Polynomial CunninghamChain.BrunBlocks

namespace Bunyakovsky.AlmostPrimeValues

open private rough_parameters from research.arxiv.«1104.1579».CunninghamBrunLowerSieve

/-- The progression removes all small fixed sieving primes. Every cutoff can
then be exceeded by a Brun level z with an explicit bound for its parameter. -/
theorem rough_progression (f : ℤ[X]) (hs : SchinzelCondition {f}) :
    ∃ b W : ℕ, 0 < W ∧ ∀ X : ℕ, ∃ z t : ℕ, X < z ∧ z < t ∧
      t ≤ z^(324*f.natDegree+32) ∧
      ∀ p : ℕ, p.Prime → p ≤ z → ¬(p:ℤ) ∣ f.eval (b+W*(t:ℤ)) := by
  classical
  let H := 2*f.natDegree+2
  obtain ⟨b,W,hw,small,away⟩ := small_prime_progression f hs H
  refine ⟨b,W,hw,?_⟩
  intro X
  obtain ⟨z,t,hz,ht,hsize,hfree⟩ := rough_parameters f.natDegree H (by dsimp [H]; omega)
    (by dsimp [H]; omega) (forbidden f b W) (fun p hp _ ↦ forbidden_count f b W p hp) X
  refine ⟨z,t,hz,ht,hsize,fun p hp hpz hd ↦ ?_⟩
  by_cases low : p ≤ H
  · exact small p hp low t hd
  · exact hfree p hp (by omega) hpz ((hit_iff hs hp (away p hp (by omega))).mpr hd)

end Bunyakovsky.AlmostPrimeValues

#print axioms Bunyakovsky.AlmostPrimeValues.rough_progression
