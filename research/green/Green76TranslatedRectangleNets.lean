import FormalConjectures.GreensOpenProblems.«76»

/-! Translation preserves rectangle richness and the number of auxiliary sites. -/

namespace Green76TranslatedRectangleNets

open Finset Green76

abbrev Point := ℝ × ℝ

/-- Translate a finite set of input or net points. -/
noncomputable def shift (u : Point) (A : Finset Point) : Finset Point :=
  A.map (Equiv.addRight u).toEmbedding

theorem mem_shift {u x : Point} {A : Finset Point} :
    x ∈ shift u A ↔ ∃ y ∈ A, y+u=x := Finset.mem_map

theorem cancel (u : Point) (A : Finset Point) : shift (-u) (shift u A) = A := by
  ext x
  simp only [mem_shift]
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,rfl⟩
    simpa using hy
  · intro h
    exact ⟨_,⟨x,h,rfl⟩,by simp⟩

theorem card_shift (u : Point) (A : Finset Point) : (shift u A).card = A.card := card_map _

theorem outside (u : Point) (A B : Finset Point) :
    (shift u B \ shift u A).card = (B \ A).card := by
  rw [shift,shift,←Finset.map_sdiff,card_map]

theorem uniform (u : Point) {A B : Finset Point} {k : ℕ} (hit : HitsRichRectangles k A B) :
    HitsRichRectangles k (shift u A) (shift u B) := by
  classical
  intro a b rich
  have rect (x : Point) : x+u ∈ Set.Icc a b ↔ x ∈ Set.Icc (a-u) (b-u) := by
    simp only [Set.mem_Icc,sub_le_iff_le_add,le_sub_iff_add_le]
  have filterEq : (shift u A).filter (fun x => x ∈ Set.Icc a b) =
      shift u (A.filter fun x => x ∈ Set.Icc (a-u) (b-u)) := by
    ext z
    simp only [mem_filter,mem_shift]
    constructor
    · rintro ⟨⟨x,h,rfl⟩,hx⟩
      exact ⟨x,⟨h,(rect x).mp hx⟩,rfl⟩
    · rintro ⟨x,⟨h,hx⟩,rfl⟩
      exact ⟨⟨x,h,rfl⟩,(rect x).mpr hx⟩
  rw [filterEq,card_shift] at rich
  obtain ⟨x,hx,h⟩ := hit _ _ rich
  exact ⟨x+u,mem_shift.mpr ⟨x,hx,rfl⟩,(rect x).mpr h⟩

/-- An integer weight charges the points outside the input in addition to the
total cardinality. -/
noncomputable def cost (c : ℕ) (A B : Finset Point) : ℕ := B.card + c*(B \ A).card

theorem cost_shift (c : ℕ) (u : Point) (A B : Finset Point) :
    cost c (shift u A) (shift u B) = cost c A B := by rw [cost,cost,outside,card_shift]

theorem lower_shift {c k l : ℕ} (u : Point) {A : Finset Point}
    (lower : ∀ B, HitsRichRectangles k A B → l ≤ cost c A B) :
    ∀ B, HitsRichRectangles k (shift u A) B → l ≤ cost c (shift u A) B := by
  intro B hit
  have left := uniform (-u) hit
  rw [cancel] at left
  have bound := lower _ left
  rwa [←cost_shift c (-u) (shift u A) B,cancel]

end Green76TranslatedRectangleNets

#print axioms Green76TranslatedRectangleNets.Point
#print axioms Green76TranslatedRectangleNets.shift
#print axioms Green76TranslatedRectangleNets.mem_shift
#print axioms Green76TranslatedRectangleNets.cancel
#print axioms Green76TranslatedRectangleNets.card_shift
#print axioms Green76TranslatedRectangleNets.outside
#print axioms Green76TranslatedRectangleNets.uniform
#print axioms Green76TranslatedRectangleNets.cost
#print axioms Green76TranslatedRectangleNets.cost_shift
#print axioms Green76TranslatedRectangleNets.lower_shift
