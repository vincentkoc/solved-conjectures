import Erdos478PrimeSpacingBudget

/-! # Counting exceptional primes through each cutoff -/
namespace Erdos478.PrimeSpacing
open Real Finset
open scoped Classical
noncomputable section

/-- Split an arbitrary set of natural numbers at the square root of the cutoff. -/
theorem count_from_high {X : ℕ} (hX : 1<X) (B : Finset ℕ) {W : ℝ}
    (weighted : (((B.filter fun p : ℕ => sqrt (X:ℝ)≤(p:ℝ)).card):ℝ)*log (sqrt X)≤W) :
    (B.card:ℝ)*log X≤(sqrt X+1)*log X+2*W := by
  let small := range (⌊sqrt (X:ℝ)⌋₊+1)
  let large := B.filter fun p : ℕ => sqrt (X:ℝ)≤(p:ℝ)
  have x : (1:ℝ)<X := by exact_mod_cast hX
  have cover : B⊆small∪large := by
    intro p hp
    by_cases ge : sqrt (X:ℝ)≤p
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,ge⟩)
    · exact mem_union_left _ (mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (le_of_not_ge ge))))
  have sz := (card_le_card cover).trans (card_union_le ..)
  change B.card≤(range _).card+large.card at sz
  rw [card_range] at sz
  have realSize : (B.card:ℝ)≤(⌊sqrt (X:ℝ)⌋₊:ℝ)+1+large.card := by exact_mod_cast sz
  have low : (B.card:ℝ)≤sqrt X+1+large.card := by linarith [Nat.floor_le (sqrt_nonneg (X:ℝ))]
  have high := weighted
  change (large.card:ℝ)*log (sqrt X)≤_ at high
  rw [log_sqrt (Nat.cast_nonneg X)] at high
  have total := mul_le_mul_of_nonneg_right low (log_pos x).le
  change (B.card:ℝ)*log X≤_
  linarith only [total,high]

/-- Splitting at the square root turns the certificate budget into a bound
for the unweighted number of exceptional primes. -/
theorem count_budget {X : ℕ} (hX : 1<X) {K S : ℕ → ℕ} (hk : Monotone K) (hs : Monotone S) :
    ((exceptional X K S).card : ℝ)*log X ≤
      (sqrt X+1)*log X+2*budget (K X) (S X) :=
  count_from_high hX _ (high_prime_bound X hk hs (sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))))

#print axioms count_from_high
#print axioms count_budget
end
end Erdos478.PrimeSpacing
