import Mathlib

/-! The overlap columns of two consecutive palindrome lengths are the edges of a single path. -/

namespace Green95MirrorPathColumns

def longIndex (n i : ℕ) := 2 * min i (n-1-i)
def shortIndex (n i : ℕ) := 2 * min i (n-2-i) + 1

def column (n j : ℕ) := if j % 2 = 0 then j/2 else n-2-j/2

theorem long_lt {n i : ℕ} (hi : i < n) : longIndex n i < n := by
  simp only [longIndex, Nat.min_def]
  split_ifs <;> omega

theorem short_lt {n i : ℕ} (hi : i+1 < n) : shortIndex n i < n := by
  simp only [shortIndex, Nat.min_def]
  split_ifs <;> omega

theorem long_mirror {n i : ℕ} (hi : i < n) : longIndex n (n-1-i) = longIndex n i := by
  unfold longIndex
  rw [show n-1-(n-1-i) = i by omega, min_comm]

theorem short_mirror {n i : ℕ} (hi : i+1 < n) : shortIndex n (n-2-i) = shortIndex n i := by
  unfold shortIndex
  rw [show n-2-(n-2-i) = i by omega, min_comm]

theorem edge_lt {n j : ℕ} (hj : j+1 < n) : column n j + 1 < n := by
  unfold column
  split <;> omega

theorem forward {n j : ℕ} (hj : j+1 < n) (he : j % 2 = 0) :
    longIndex n (column n j) = j ∧ shortIndex n (column n j) = j+1 := by
  simp only [column, he, if_pos, longIndex, shortIndex, Nat.min_def]
  split_ifs <;> omega

theorem backward {n j : ℕ} (hj : j+1 < n) (ho : j % 2 ≠ 0) :
    longIndex n (column n j) = j+1 ∧ shortIndex n (column n j) = j := by
  simp only [column, if_neg ho, longIndex, shortIndex, Nat.min_def]
  split_ifs <;> omega

theorem index_edge {n j : ℕ} (hj : j+1 < n) (w : ℕ → ℕ) :
    w (longIndex n (column n j)) + w (shortIndex n (column n j)) = w j + w (j+1) := by
  by_cases he : j % 2 = 0
  · rw [(forward hj he).1, (forward hj he).2]
  · rw [(backward hj he).1, (backward hj he).2, add_comm]

theorem column_covered {n i : ℕ} (hi : i+1 < n) : ∃ j, j+1 < n ∧ column n j = i := by
  by_cases h : 2*i+2 ≤ n
  · exact ⟨2*i, by omega, by simp [column]⟩
  · refine ⟨2*(n-2-i)+1, by omega, ?_⟩
    simp [column]
    omega

theorem path_unique {n : ℕ} {w v : ℕ → ℕ} (h₀ : w 0 = v 0)
    (h : ∀ i, i+1 < n → w (longIndex n i) + w (shortIndex n i) =
      v (longIndex n i) + v (shortIndex n i)) :
    ∀ j < n, w j = v j := by
  intro j
  induction j with
  | zero => exact fun _ => h₀
  | succ j ih =>
    intro hj
    have he := h (column n j) (edge_lt hj)
    rw [index_edge hj, index_edge hj] at he
    exact Nat.add_left_cancel ((ih (by omega)) ▸ he)

end Green95MirrorPathColumns
