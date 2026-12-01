import Green97PeriodicMainTerm

/-! The relative toroidal counting question reduces to boards with trivial translation stabilizer. -/

namespace Green97TranslationFreeReduction

open Filter Green97 Green97GraphTranslationStabilizer Green97ToroidalBoardCount
open Green97TranslationFixedCount Green97PeriodicQueensBound Green97PeriodicMainTerm
open Green97ToroidalRootGrowth Green97PeriodGapEstimate
open scoped Topology Asymptotics

noncomputable def freeCount (n : ℕ) : ℕ := numToroidalQueens n - periodic n

theorem free_count_literal (n : ℕ) [NeZero n] : freeCount n =
    restrictedCount n (fun f ↦ Nat.card (graphStabilizer f) = 1) := by
  classical
  have hp (f : ZMod n → ZMod n) : 0 < Nat.card (graphStabilizer f) := Nat.card_pos
  let B := Finset.univ.filter (IsToroidalQueens (n := n))
  let P := fun σ ↦ 1 < Nat.card (graphStabilizer (columns n σ))
  have he := Finset.card_filter_add_card_filter_not (s := B) P
  have hneg : (B.filter (fun σ ↦ ¬ P σ)) = B.filter
      (fun σ ↦ Nat.card (graphStabilizer (columns n σ)) = 1) := by
    ext σ
    simp only [Finset.mem_filter, P]
    exact and_congr_right (fun _ ↦ by have := hp (columns n σ); omega)
  rw [hneg] at he
  have he' : periodicCount n + restrictedCount n
      (fun f ↦ Nat.card (graphStabilizer f) = 1) = numToroidalQueens n := by
    simpa only [B, P, Finset.filter_filter, periodicCount, restrictedCount, numToroidalQueens] using he
  unfold freeCount periodic
  rw [dif_neg (NeZero.ne n)]
  omega

theorem free_asymptotic (bk : type_of% @Green97.green_97.variants.bowtell_keevash) :
    (fun n ↦ (freeCount n : ℝ)) ~[toroidalDegrees] (fun n ↦ (numToroidalQueens n : ℝ)) := by
  apply Asymptotics.IsEquivalent.symm
  have l : toroidalDegrees ≤ atTop := inf_le_left
  apply equivalent_of_error l numToroidalQueens freeCount
  obtain ⟨c, hc, he⟩ := bowtell_keevash_lower bk
  filter_upwards [he, l (eventually_ge_atTop 8), l (eventually_ge_atTop ((2*(2*c))^4))]
    with n ht hn hbig
  have hn0 : 0 < n := by omega
  have : NeZero n := ⟨hn0.ne'⟩
  have p2 := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
  have hper := periodic_le n
  have hhalf : n / n.minFac ≤ n/2 := Nat.div_le_div_left p2 (by decide)
  have hU : periodic n ≤ n^2*n^(n/2) := by
    rw [periodic, dif_neg (NeZero.ne n)]
    exact hper.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn0 hhalf))
  have hx := geometric_gap 1 (2*c) n n (one_mul n).symm hn0 (by omega) hbig
  have hraw : 4^n * periodic n ≤ numToroidalQueens n := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos hc n)
    calc
      c^n*(4^n*periodic n) = (2*(2*c))^n * periodic n := by
        rw [← mul_assoc, ← mul_pow]; congr 2; ring
      _ ≤ n^n := (Nat.mul_le_mul_left _ hU).trans hx
      _ ≤ _ := ht
  have hpos : 0 < numToroidalQueens n := by
    by_contra! hz
    simp [Nat.eq_zero_of_le_zero hz, hn0.ne'] at ht
  have hpow : 2^n + 1 ≤ 4^n := by
    have h2 : 2 ≤ 2^n := by simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ n))
    rw [show 4 = 2*2 by decide, mul_pow]; nlinarith
  have hu : 2^n*periodic n + periodic n ≤ numToroidalQueens n := by
    have := (Nat.mul_le_mul_right (periodic n) hpow).trans hraw
    simpa only [add_mul, one_mul] using this
  have hu0 : periodic n < numToroidalQueens n := by
    by_cases hp : periodic n = 0
    · omega
    · have hv : 0 < 2^n * periodic n := Nat.mul_pos (pow_pos (by decide) n) (by omega)
      omega
  unfold freeCount
  rw [Nat.sub_sub_self hu0.le]
  exact ⟨by omega, Nat.sub_le _ _, by omega⟩

theorem relative_iff (bk : type_of% @Green97.green_97.variants.bowtell_keevash) (a : ℕ → ℝ) :
    ((fun n ↦ (numToroidalQueens n : ℝ)) ~[toroidalDegrees] a) ↔
    ((fun n ↦ (freeCount n : ℝ)) ~[toroidalDegrees] a) :=
  ⟨(free_asymptotic bk).trans, (free_asymptotic bk).symm.trans⟩

end Green97TranslationFreeReduction
