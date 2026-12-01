import Mathlib

/-! For a chain of equal-length intervals with monotone left endpoints,
the cost of crossing each gap in the chain is the smaller of its width
and the interval length. -/

open Finset Set MeasureTheory

namespace Green94IntervalSweep

def slice (s : ℕ → ℝ) (l : ℝ) (i : ℕ) : Set ℝ :=
  Ioc (s i) (min (s i+l) (s (i+1)))

theorem disjoint_slices {s : ℕ → ℝ} (hs : Monotone s) (l : ℝ) :
    Pairwise (fun i j => Disjoint (slice s l i) (slice s l j)) := by
  intro i j hij
  rcases lt_or_gt_of_ne hij with h|h
  · exact Set.disjoint_left.mpr (fun x hx hy => not_lt_of_ge ((hx.2.trans (min_le_right _ _)).trans
      (hs (Nat.succ_le_of_lt h))) hy.1)
  · exact Set.disjoint_left.mpr (fun x hx hy => not_lt_of_ge ((hy.2.trans (min_le_right _ _)).trans
      (hs (Nat.succ_le_of_lt h))) hx.1)

theorem width (s : ℕ → ℝ) (l : ℝ) (i : ℕ) :
    volume (slice s l i)=ENNReal.ofReal (min l (s (i+1)-s i)) := by
  rw [slice,Real.volume_Ioc, ← min_sub_sub_right,add_sub_cancel_left]

theorem split_intervals (a b l : ℝ) (hab : a ≤ b) :
    Ioc a (a+l) ∪ Ioc b (b+l) = Ioc a (min (a+l) b) ∪ Ioc b (b+l) := by
  ext x
  change (a < x ∧ x ≤ a+l) ∨ (b < x ∧ x ≤ b+l) ↔
    (a < x ∧ x ≤ min (a+l) b) ∨ (b < x ∧ x ≤ b+l)
  rw [le_min_iff]
  by_cases h : x ≤ b <;> constructor <;> intro u <;> rcases u with u|u <;> grind

theorem finite_cover {s : ℕ → ℝ} (hs : Monotone s) (l : ℝ) (m : ℕ) :
    (⋃ i ≤ m, Ioc (s i) (s i+l))=(⋃ i < m, slice s l i) ∪ Ioc (s m) (s m+l) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have a : (⋃ i ≤ m+1,Ioc (s i) (s i+l))=(⋃ i ≤ m,Ioc (s i) (s i+l)) ∪ Ioc (s (m+1)) (s (m+1)+l) := by
      ext x
      simp only [mem_iUnion,mem_union]
      constructor
      · rintro ⟨i,hi,hx⟩
        rcases Nat.eq_or_lt_of_le hi with rfl|h
        · exact Or.inr hx
        · exact Or.inl ⟨i,by omega,hx⟩
      · rintro (⟨i,hi,hx⟩|hx)
        · exact ⟨i,by omega,hx⟩
        · exact ⟨m+1,by omega,hx⟩
    have b : (⋃ i < m+1,slice s l i)=(⋃ i < m,slice s l i) ∪ slice s l m := by
      ext x
      simp only [mem_iUnion,mem_union]
      constructor
      · rintro ⟨i,hi,hx⟩
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|h
        · exact Or.inr hx
        · exact Or.inl ⟨i,h,hx⟩
      · rintro (⟨i,hi,hx⟩|hx)
        · exact ⟨i,by omega,hx⟩
        · exact ⟨m,by omega,hx⟩
    rw [a,ih,union_assoc,split_intervals _ _ _ (hs (Nat.le_succ m)),b,union_assoc]
    rfl

end Green94IntervalSweep
