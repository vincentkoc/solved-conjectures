import HosoyaSplitBoxEscape

/-! Quantitative error in replacing the actual split divisors by a fixed
box, with separate control of its discarded prime factors and depths. -/
namespace Arxiv.«2211.10788».HosoyaSplitDensity
open Finset PrimaryObstructions DicksonDivisors
open scoped Classical
noncomputable section

theorem finite_loss {Y : ℕ} (S : Finset Nat.Primes) (all : ∀ q : Nat.Primes, q.val≤Y → q∈S)
    (k X : ℕ) :
    share (sifted S k) X ≤ share splitDivisor X + ((threshold S k+1:ℕ):ℝ)/X.primeCounting +
      ((largeSource Y X).card:ℝ)/X.primeCounting + ∑ l∈S,share (sourceTest (l.val^(k+1))) X := by
  let deep := S.biUnion fun l => sourcePrimes (l.val^(k+1)) X
  have cover : X.primesLE.filter (sifted S k) ⊆
      X.primesLE.filter splitDivisor ∪ range (threshold S k+1) ∪ largeSource Y X ∪ deep := by
    intro p hp
    obtain ⟨px,pass⟩ := mem_filter.mp hp
    let h : Fact p.Prime := ⟨Nat.prime_of_mem_primesLE px⟩
    by_cases hit : splitDivisor p
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨px,hit⟩)))
    by_cases bound : p≤threshold S k
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_range.mpr (by omega))))
    have upper := lt_of_not_ge bound
    have high : 11<p := (le_max_left ..).trans_lt upper
    obtain ⟨sq,fail⟩ := box_escape S k upper pass hit
    rcases fail with ⟨q,out,d⟩|⟨q,ins,d⟩
    · have beyond : Y<q.val := lt_of_not_ge fun le => out (all q le)
      exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨px,q.val,q.property,beyond,h,high,sq,d⟩))
    · exact mem_union_right _ (mem_biUnion.mpr ⟨q,ins,mem_filter.mpr ⟨px,h,high,sq,d⟩⟩)
  have ds : deep.card ≤ ∑ l∈S,(sourcePrimes (l.val^(k+1)) X).card := card_biUnion_le
  have count := card_le_card cover
  have a := card_union_le (X.primesLE.filter splitDivisor) (range (threshold S k+1))
  have b := card_union_le (X.primesLE.filter splitDivisor ∪ range (threshold S k+1)) (largeSource Y X)
  have c := card_union_le (X.primesLE.filter splitDivisor ∪ range (threshold S k+1) ∪ largeSource Y X) deep
  rw [card_range] at a
  unfold share
  rw [←sum_div,←add_div,←add_div,←add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  change _ ≤ _ + _ + _ + ∑ l∈S, ((sourcePrimes (l.val^(k+1)) X).card:ℝ)
  exact_mod_cast (show (X.primesLE.filter (sifted S k)).card ≤ _ from count.trans (c.trans
    (Nat.add_le_add (b.trans (Nat.add_le_add_right a _)) ds)))

#print axioms finite_loss
end
end Arxiv.«2211.10788».HosoyaSplitDensity
