import RowlandWindowDivisibility
import Mathlib.NumberTheory.Primorial

/-! Large prime increments in translated windows, using the exact published one-or-prime statement. -/

open Finset

namespace RowlandSequence.IncrementWindows

theorem source_target :
    (type_of% @rowland_generates_all_odd_primes) =
      (∀ {p : ℕ}, p.Prime → Odd p → ∃ n : ℕ, 2 ≤ n ∧ rowlandDiff n = p) := rfl

/-- The exact one-or-prime theorem converts a missing divisor into an actual new prime. -/
theorem prime_escape (oneOrPrime : type_of% @rowland_diff_eq_one_or_prime)
    {A K M : ℕ} (hA : 3 ≤ A) (hm : 0 < M) (hK : 2*A + M ≤ K+2) :
    ∃ n ∈ Ioc A K, (rowlandDiff n).Prime ∧ ¬ rowlandDiff n ∣ M := by
  obtain ⟨n, hn, hd⟩ := escapes hA hm hK
  have hn' := (mem_Ioc.mp hn).1
  rcases oneOrPrime (n := n) (by omega) with e | p
  · exact (hd (e ▸ one_dvd _)).elim
  · exact ⟨n, hn, p, hd⟩

theorem above_primorial (oneOrPrime : type_of% @rowland_diff_eq_one_or_prime)
    {A K B : ℕ} (hA : 3 ≤ A) (hK : 2*A + primorial B ≤ K+2) :
    ∃ n ∈ Ioc A K, (rowlandDiff n).Prime ∧ B < rowlandDiff n := by
  obtain ⟨n, hn, hp, hd⟩ := prime_escape oneOrPrime hA (primorial_pos B) hK
  exact ⟨n, hn, hp, lt_of_not_ge (fun h => hd (hp.dvd_primorial_iff.mpr h))⟩

/-- The largest actual jump grows at least logarithmically in the excess over twice the
starting index: every threshold `B` with `4^B ≤ K+2-2*A` is strictly exceeded. -/
theorem logarithmic_window (oneOrPrime : type_of% @rowland_diff_eq_one_or_prime)
    {A K B : ℕ} (hA : 3 ≤ A) (hK : 2*A + 4^B ≤ K+2) :
    ∃ n ∈ Ioc A K, (rowlandDiff n).Prime ∧ B < rowlandDiff n := by
  apply above_primorial oneOrPrime hA
  have := primorial_le_four_pow B
  omega

#print axioms RowlandSequence.IncrementWindows.source_target
#print axioms RowlandSequence.IncrementWindows.prime_escape
#print axioms RowlandSequence.IncrementWindows.above_primorial
#print axioms RowlandSequence.IncrementWindows.logarithmic_window

end RowlandSequence.IncrementWindows
