import ShanksRecordPlateaus

/-! Consecutive records surrounding a real cutoff in the pinned strict inequality. -/
namespace MaximalPrimeGap.RecordInterpolation
open Finset Filter
open scoped Topology

abbrev Record := {n : ℕ // IsMaximalPrimeGapIndex n}
abbrev InfiniteRecords := Set.Infinite {n : ℕ | IsMaximalPrimeGapIndex n}

noncomputable def below (n : ℕ) : Record := by
  classical
  exact ⟨Nat.findGreatest IsMaximalPrimeGapIndex (n-1),
    Nat.findGreatest_spec (Nat.zero_le _) isMaximalPrimeGapIndex_zero⟩

theorem below_lt {n : ℕ} (hn : 0 < n) : (below n).val < n := by
  classical
  have := Nat.findGreatest_le (P:=IsMaximalPrimeGapIndex) (n-1)
  change Nat.findGreatest _ _ < n
  omega

theorem le_below {n : ℕ} (r : Record) (hr : r.val<n) : r ≤ below n := by
  classical
  exact Nat.le_findGreatest (by omega) r.property

theorem above_exists (h : InfiniteRecords) (n : ℕ) : ∃ r, n ≤ r ∧ IsMaximalPrimeGapIndex r := by
  obtain ⟨r,hr,hle⟩ := h.exists_gt n
  exact ⟨r,hle.le,hr⟩

noncomputable def above (h : InfiniteRecords) (n : ℕ) : Record := by
  classical
  exact ⟨Nat.find (above_exists h n),(Nat.find_spec (above_exists h n)).2⟩

theorem le_above (h : InfiniteRecords) (n : ℕ) : n ≤ (above h n).val := by
  classical
  exact (Nat.find_spec (above_exists h n)).1

theorem above_le (h : InfiniteRecords) {n : ℕ} (r : Record) (hr : n≤r.val) : above h n ≤ r := by
  classical
  exact Nat.find_min' (above_exists h n) ⟨hr,r.property⟩

theorem bracket (h : InfiniteRecords) {n : ℕ} (hn : 0 < n) :
    runningMax n = primeGap (below n).val ∧ runningMax (above h n).val = primeGap (below n).val := by
  have hlow := below_lt hn
  have hhigh := le_above h n
  have no (k : ℕ) (hk : (below n).val < k) (hk' : k < (above h n).val) :
      ¬ IsMaximalPrimeGapIndex k := by
    intro hrec
    rcases lt_or_ge k n with hl|hl
    · exact hk.not_ge (le_below ⟨k,hrec⟩ hl)
    · exact hk'.not_ge (above_le h ⟨k,hrec⟩ hl)
  exact ⟨plateau (below n).property hlow (fun k h₁ h₂ => no k h₁ (h₂.trans_le hhigh)),
    plateau (below n).property (hlow.trans_le hhigh) no⟩

noncomputable abbrev cut (x : ℝ) := Nat.primeCounting' ⌈x⌉₊

theorem prime_lt_iff {n : ℕ} {x : ℝ} : (p n : ℝ) < x ↔ n < cut x := by
  rw [←Nat.lt_ceil]
  exact (Nat.lt_nth_iff_count_lt Nat.infinite_setOfPred_prime).symm

theorem cut_tendsto : Tendsto cut atTop atTop := Nat.tendsto_primeCounting'.comp tendsto_nat_ceil_atTop

theorem below_tendsto : Tendsto below atTop atTop := by
  apply tendsto_atTop.2
  intro b
  exact (eventually_gt_atTop b.val).mono (fun _ hn => le_below b hn)

theorem above_tendsto (h : InfiniteRecords) : Tendsto (above h) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  exact (eventually_ge_atTop b.val).mono (fun n hn => hn.trans (le_above h n))

#print axioms MaximalPrimeGap.RecordInterpolation.bracket
#print axioms MaximalPrimeGap.RecordInterpolation.prime_lt_iff
#print axioms MaximalPrimeGap.RecordInterpolation.below_tendsto
#print axioms MaximalPrimeGap.RecordInterpolation.above_tendsto
end MaximalPrimeGap.RecordInterpolation
