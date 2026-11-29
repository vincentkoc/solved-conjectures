import Green53ErasurePositionExchange

/-! # Earliest and latest erasures give the extremal rank weights -/

open scoped Pointwise

namespace Green53MaskSpectrum

theorem move_drop_right (N m : ℕ) (front back : List Bool) (k : ℕ) (g : ℕ→ℕ)
    (cap : m≤N) :
    rank_schedule N (front++false::(List.replicate k true++back)) g m ≤
      rank_schedule N (front++List.replicate k true++false::back) g m := by
  induction k generalizing front with
  | zero => simp
  | succ k ih =>
    have a := (later_erasure_le N m front (List.replicate k true++back) g cap)
    have b := ih (front++[true])
    simp only [List.append_assoc,List.singleton_append] at b
    simpa only [List.replicate_succ,List.cons_append,List.append_assoc] using a.trans b

theorem move_keep_right (N m : ℕ) (front back : List Bool) (k : ℕ) (g : ℕ→ℕ)
    (cap : m≤N) :
    rank_schedule N (front++List.replicate k false++true::back) g m ≤
      rank_schedule N (front++true::(List.replicate k false++back)) g m := by
  induction k generalizing front with
  | zero => simp
  | succ k ih =>
    have a := (later_erasure_le N m front (List.replicate k false++back) g cap)
    have b := ih (front++[false])
    simp only [List.append_assoc,List.singleton_append] at b
    simpa only [List.replicate_succ,List.cons_append,List.append_assoc] using b.trans a

theorem sorted_bounds (N m : ℕ) (front word back : List Bool) (g : ℕ→ℕ)
    (cap : m≤N) :
    rank_schedule N (front++List.replicate (word.count false) false++List.replicate (word.count true) true++back) g m ≤
      rank_schedule N (front++word++back) g m ∧
    rank_schedule N (front++word++back) g m ≤
      rank_schedule N (front++List.replicate (word.count true) true++List.replicate (word.count false) false++back) g m := by
  induction word generalizing front with
  | nil => simp
  | cons b word ih =>
    have h := ih (front++[b])
    simp only [List.append_assoc,List.singleton_append] at h
    cases b
    · have a := move_drop_right N m front (List.replicate (word.count false) false++back) (word.count true) g cap
      simp only [List.append_assoc] at a
      simpa [List.replicate_succ,List.append_assoc] using And.intro h.1 (h.2.trans a)
    · have a := move_keep_right N m front (List.replicate (word.count true) true++back) (word.count false) g cap
      simp only [List.append_assoc] at a
      simpa [List.replicate_succ,List.append_assoc] using And.intro (a.trans h.1) h.2

end Green53MaskSpectrum

#print axioms Green53MaskSpectrum.move_drop_right
#print axioms Green53MaskSpectrum.move_keep_right
#print axioms Green53MaskSpectrum.sorted_bounds
