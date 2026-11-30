import Mathlib

/-! Counting frequency cells that can meet a shorter parent interval.
All intervals are half-open on one common integer grid. -/

namespace Green86FrequencyCellCounts

open Finset

/-- The `q`th copy of cell number `j` starts here when each cell has width `v`. -/
def start (n j v q : ℕ) : ℕ := (n*q+j)*v

def children (n j v b lo u : ℕ) : Finset ℕ :=
  (range b).filter (fun q => lo < start n j v q+v ∧ start n j v q < lo+u)

theorem contains {n j v b lo u q x : ℕ} (hq : q < b) (p₁ : lo≤x) (p₂ : x < lo+u)
    (c₁ : start n j v q≤x) (c₂ : x < start n j v q+v) :
    q ∈ children n j v b lo u :=
  mem_filter.mpr ⟨mem_range.mpr hq,p₁.trans_lt c₂,c₁.trans_lt p₂⟩

/-- The sum of the child widths is at most `u/n + 2v`, after clearing `n`. -/
theorem count {n : ℕ} (hn : 1≤n) (j v b lo u : ℕ) :
    (children n j v b lo u).card*(n*v) ≤ u+2*(n*v) := by
  let T := children n j v b lo u
  change T.card*(n*v) ≤ _
  by_cases ne : T.Nonempty
  · let s := T.min' ne
    let t := T.max' ne
    have hs : s ∈ T := min'_mem T ne
    have ht : t ∈ T := max'_mem T ne
    have st : s ≤ t := min'_le T t ht
    have sub : T ⊆ Icc s t := fun x hx => mem_Icc.mpr ⟨min'_le T x hx,le_max' T x hx⟩
    have size := card_le_card sub
    rw [Nat.card_Icc] at size
    have counted := Nat.mul_le_mul_right (n*v) size
    have loS := (mem_filter.mp hs).2.1
    have hiT := (mem_filter.mp ht).2.2
    change lo < start n j v s+v at loS
    change start n j v t < lo+u at hiT
    have w : v ≤ n*v := by simpa using Nat.mul_le_mul_right v hn
    have eq : (t+1-s)*(n*v)+start n j v s = start n j v t+n*v := by
      obtain ⟨k,eq⟩ := Nat.exists_eq_add_of_le st
      rw [eq]
      have diff : s+k+1-s=k+1 := by omega
      rw [diff]; unfold start; ring
    omega
  · have zero : T=∅ := Finset.not_nonempty_iff_eq_empty.mp ne
    simp [zero]

end Green86FrequencyCellCounts

#print axioms Green86FrequencyCellCounts.start
#print axioms Green86FrequencyCellCounts.children
#print axioms Green86FrequencyCellCounts.contains
#print axioms Green86FrequencyCellCounts.count
