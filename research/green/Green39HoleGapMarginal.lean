import Green39SpacingLowerBounds

/-! # Exact marginal for a gap that detects failure of a singly punctured interval -/

open Finset Green39SpacingLowerBounds
open scoped Classical

namespace Green39HoleGapMarginal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def box (i j : ι) (n a b : ℕ) : Finset (ι →₀ ℕ) :=
  ((univ : Finset ι).finsuppAntidiag n).filter fun f => a ≤ f i ∧ b ≤ f j

def tail (k n v : ℕ) := (k+(n-v)-1).choose (n-v)

theorem box_card {i j : ι} (distinct : i≠j) {n a b : ℕ} (room : a+b ≤ n) :
    (box i j n a b).card = tail (Fintype.card ι) n (a+b) := by
  let v : ι →₀ ℕ := Finsupp.single i a+Finsupp.single j b
  have mass : (∑ l, v l)=a+b := by
    simp [v, Finsupp.single_apply, sum_add_distrib]
  have test (f : ι →₀ ℕ) : v ≤ f ↔ a ≤ f i ∧ b ≤ f j := by
    constructor
    · intro h
      exact ⟨by simpa [v, distinct.symm] using h i, by simpa [v, distinct] using h j⟩
    · rintro ⟨hi,hj⟩ l
      by_cases x : i=l
      · subst l; simpa [v, distinct.symm] using hi
      by_cases y : j=l
      · subst l; simpa [v, distinct] using hj
      simp [v, x, y]
  have exact_count := count v (n-(a+b))
  simpa only [mass, Nat.sub_add_cancel room, test, box, tail] using exact_count

/-- Vacancies are attributed to the preceding gap. The overlap term uses the same
gap exceeding the full interval length and the next one exceeding the hole offset. -/
theorem marginal {i j : ι} (distinct : i≠j) {n m t : ℕ} (interior : t < m) (room : m+t ≤ n) :
    ((box i j n m 0) ∪ (box i j n (m-t-1) t)).card + tail (Fintype.card ι) n (m+t) =
      tail (Fintype.card ι) n m + tail (Fintype.card ι) n (m-1) := by
  have infimum : box i j n m 0 ∩ box i j n (m-t-1) t = box i j n m t := by
    ext f
    simp only [box, mem_inter, mem_filter, Nat.zero_le, and_true]
    constructor
    · intro h; exact ⟨h.1.1, h.1.2, h.2.2.2⟩
    · rintro ⟨hs, hm, ht⟩; exact ⟨⟨hs,hm⟩,hs,by omega,ht⟩
  have h := card_union_add_card_inter (box i j n m 0) (box i j n (m-t-1) t)
  rw [infimum, box_card distinct room, box_card distinct (show m+0 ≤ n by omega),
    box_card distinct (show m-t-1+t ≤ n by omega), Nat.add_zero,
    show m-t-1+t=m-1 by omega] at h
  exact h

/-- Empty-site counts are one less than their corresponding positive gaps. -/
def obstruction (m t left right : ℕ) : Prop :=
  m ≤ left ∨ (m-t-1 ≤ left ∧ t ≤ right)

theorem single_cost {m t left right : ℕ} (inside : t < m)
    (bad : obstruction m t left right) : m-1 ≤ left+right := by
  rcases bad with h|⟨_,_⟩ <;> omega

/-- Two adjacent obstruction keys use three gaps. Once the hole has been
reflected into the nearer half of the interval, their cost is at least
three halves of the interval length up to the integer endpoint correction. -/
theorem adjacent_cost {m t x y z : ℕ} (inside : t < m)
    (first : obstruction m t x y) (second : obstruction m t y z) :
    2*m-t-2 ≤ x+y+z := by
  rcases first with h|⟨_,_⟩ <;> rcases second with h'|⟨_,_⟩ <;> omega

#print axioms single_cost
#print axioms adjacent_cost
#print axioms box_card
#print axioms marginal

end Green39HoleGapMarginal
