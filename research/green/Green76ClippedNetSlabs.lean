import Green76TranslatedRectangleNets

/-! A global net restricts to local nets in separated vertical half-planes. -/

namespace Green76ClippedNetSlabs

open Finset Green76 Green76TranslatedRectangleNets

theorem negative {A D B : Finset Point} {k : ℕ} (sub : A ⊆ D)
    (neg : ∀ x ∈ A, x.1 ≤ -1) (hit : HitsRichRectangles k D B) :
    HitsRichRectangles k A (B.filter fun x => x.1 < 0) := by
  classical
  intro a b rich
  let hi : Point := (min b.1 (-1),b.2)
  have contain : (A.filter fun x => x ∈ Set.Icc a b) ⊆ D.filter fun x => x ∈ Set.Icc a hi := by
    intro x hx
    obtain ⟨h,lo,up⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨sub h,lo,le_min up.1 (neg _ h),up.2⟩
  obtain ⟨x,hx,lo,h⟩ := hit a hi (rich.trans (card_le_card contain))
  exact ⟨x,mem_filter.mpr ⟨hx,lt_of_le_of_lt (h.1.trans (min_le_right _ _)) (by norm_num)⟩,
    lo,h.1.trans (min_le_left _ _),h.2⟩

theorem positive {A D B : Finset Point} {k : ℕ} (sub : A ⊆ D)
    (pos : ∀ x ∈ A, 1 ≤ x.1) (hit : HitsRichRectangles k D B) :
    HitsRichRectangles k A (B.filter fun x => ¬x.1 < 0) := by
  classical
  intro a b rich
  let lo : Point := (max a.1 1,a.2)
  have contain : (A.filter fun x => x ∈ Set.Icc a b) ⊆ D.filter fun x => x ∈ Set.Icc lo b := by
    intro x hx
    obtain ⟨h,low,up⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨sub h,⟨max_le low.1 (pos _ h),low.2⟩,up⟩
  obtain ⟨x,hx,h,up⟩ := hit lo b (rich.trans (card_le_card contain))
  exact ⟨x,mem_filter.mpr ⟨hx,not_lt.mpr ((by norm_num : (0:ℝ) ≤ 1).trans
    ((le_max_right _ _).trans h.1))⟩,⟨(le_max_left _ _).trans h.1,h.2⟩,up⟩

/-- Separating the inputs makes the auxiliary charge exactly additive. -/
theorem split (c : ℕ) (A D B : Finset Point) (hA : ∀ x ∈ A, x.1 ≤ -1)
    (hD : ∀ x ∈ D, 1 ≤ x.1) :
    cost c A (B.filter fun x => x.1 < 0) + cost c D (B.filter fun x => ¬x.1 < 0) =
      cost c (A ∪ D) B := by
  classical
  let p (x : Point) := x.1 < 0
  have left : B.filter p \ A = (B \ (A ∪ D)).filter p := by
    ext x
    by_cases e : p x
    · have d : x ∉ D := fun h => (not_lt_of_ge ((by norm_num : (0:ℝ) ≤ 1).trans (hD x h))) e
      simp [e,d,and_comm]
    · simp [e]
  have right : (B.filter fun x => ¬p x) \ D = (B \ (A ∪ D)).filter fun x => ¬p x := by
    ext x
    by_cases e : p x
    · simp [e]
    · have a : x ∉ A := fun h => e (lt_of_le_of_lt (hA x h) (by norm_num))
      simp [e,a,and_comm]
  have parts (C : Finset Point) : (C.filter p).card + (C.filter fun x => ¬p x).card = C.card :=
    card_filter_add_card_filter_not p
  change _ + c * ((B.filter p) \ A).card + (_ + c * ((B.filter fun x => ¬p x) \ D).card) =
    _ + c * (B \ (A ∪ D)).card
  rw [left,right,←parts (B \ (A ∪ D)),Nat.mul_add,←parts B]
  simp only [p]
  omega

end Green76ClippedNetSlabs

#print axioms Green76ClippedNetSlabs.negative
#print axioms Green76ClippedNetSlabs.positive
#print axioms Green76ClippedNetSlabs.split
