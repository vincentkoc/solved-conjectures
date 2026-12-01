import WallLucasAllTraceLevels
import WallLucasUniformWindows

/-! Exact translated counts and prime-uniform detection at freely chosen test levels. -/

set_option pp.fullNames true

namespace WallSunSun.TraceCounts

open Finset Filter Arxiv.«2211.10788»
open scoped Topology

def levelHits (p k A H : ℕ) : Finset ℕ := (Ioc A (A + H)).filter (fun m =>
  lucasNumber (m * p ^ (k + 1)) ≡ lucasNumber (m * p ^ k) [ZMOD (p : ℤ)^(k + 2)])

theorem level_hits_eq {p : ℕ} (hp : p.Prime) (ho : Odd p) (k A H : ℕ) :
    levelHits p k A H = if p = 5 ∧ k ≠ 0 then Ioc A (A + H) else hits p A H := by
  split_ifs with h
  · ext m
    exact Finset.mem_filter.trans (and_iff_left ((all_levels hp ho k m).mpr (Or.inr (Or.inl h))))
  · ext m
    simp [levelHits, hits, all_levels hp ho, prime_square_test hp ho, h]

open Classical in
theorem exact_count {p : ℕ} [Fact p.Prime] (ho : Odd p) (k A H : ℕ) :
    let z := fibonacciStepRank p 1
    (levelHits p k A H).card = if IsWallSunSunPrime p ∨ (p = 5 ∧ k ≠ 0) then H else
      floorDifference A H p + floorDifference A H z - floorDifference A H (p.lcm z) := by
  dsimp only
  rw [level_hits_eq Fact.out ho]
  by_cases ram : p = 5 ∧ k ≠ 0
  · rw [if_pos ram, if_pos (Or.inr ram), Nat.card_Ioc]
    omega
  · rw [if_neg ram]
    by_cases hw : IsWallSunSunPrime p
    · rw [if_pos (Or.inl hw)]
      exact card_hits_special hw ho A H
    · rw [if_neg (not_or_intro hw ram)]
      have h := card_hits_ordinary ho hw A H
      omega

theorem original {P : ℕ → ℕ} (K A H : ℕ → ℕ) (pr : ∀ᶠ n in atTop, (P n).Prime ∧ Odd (P n))
    (large : Tendsto P atTop atTop) (wide : Tendsto H atTop atTop) :
    Tendsto (fun n => |((levelHits (P n) (K n) (A n) (H n)).card : ℝ) / H n -
      specialIndicator (P n)|) atTop (𝓝 0) := by
  apply (original_frequency P A H pr large wide).congr'
  filter_upwards [pr, large.eventually (eventually_ge_atTop 6)] with n h hn
  have h5 : P n ≠ 5 := by omega
  simp [level_hits_eq h.1 h.2, h5]

#print axioms WallSunSun.TraceCounts.level_hits_eq
#print axioms WallSunSun.TraceCounts.exact_count
#print axioms WallSunSun.TraceCounts.original

end WallSunSun.TraceCounts
