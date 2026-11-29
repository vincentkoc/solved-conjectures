import Green53PositiveRankTransfers

/-! # Moving an erasure one place later strictly increases every positive terminal statistic -/

open scoped Pointwise

namespace Green53MaskSpectrum

theorem adjacent_gain (N m : ℕ) (le : m≤N) (g : ℕ→ℕ) :
    rank_step N true (rank_step (2*N) false g) m =
      rank_step N false (rank_step (2*N) true g) m+m*m*g (2*m) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le le
  simp only [rank_step,if_true,Bool.false_eq_true,if_false,add_zero,
    show m+n-m=n by omega,show 2*(m+n)-m=m+2*n by omega]
  ring

theorem later_erasure_strict (N m : ℕ) (front back : List Bool) (g : ℕ→ℕ) (hm : 0 < m) (le : m≤N)
    (positive : ∀ i,0 < i → 0 < g i) :
    rank_schedule N (front++false::true::back) g m < rank_schedule N (front++true::false::back) g m := by
  rw [schedule_append,schedule_append]
  apply schedule_strict N m front _ _ hm le
  intro i hi cap
  let P := 2^front.length*N
  let h := rank_schedule (2*(2*P)) back g
  change rank_step P false (rank_step (2*P) true h) i < rank_step P true (rank_step (2*P) false h) i
  rw [adjacent_gain P i cap]
  have gt : 0 < h (2*i) := schedule_pos _ _ _ _ (by omega) positive
  exact Nat.lt_add_of_pos_right (Nat.mul_pos (Nat.mul_pos hi hi) gt)

theorem later_erasure_le (N m : ℕ) (front back : List Bool) (g : ℕ→ℕ) (cap : m≤N) :
    rank_schedule N (front++false::true::back) g m ≤ rank_schedule N (front++true::false::back) g m := by
  rw [schedule_append,schedule_append]
  apply schedule_mono N m front _ _ cap
  intro i hi
  let P := 2^front.length*N
  let h := rank_schedule (2*(2*P)) back g
  change rank_step P false (rank_step (2*P) true h) i ≤ rank_step P true (rank_step (2*P) false h) i
  rw [adjacent_gain P i hi]
  omega

end Green53MaskSpectrum

#print axioms Green53MaskSpectrum.adjacent_gain
#print axioms Green53MaskSpectrum.later_erasure_strict
#print axioms Green53MaskSpectrum.later_erasure_le
