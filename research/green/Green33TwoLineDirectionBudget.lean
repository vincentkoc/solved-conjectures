import Green33AffineDirectionChanges

/-! The directions available on a reducible conic are bounded by the cross pairs. -/

open Finset
open scoped Classical

namespace Green33AffineSecants

variable {F : Type*} [Field F]

structure Line (F : Type*) [Field F] where
  a : F
  b : F
  c : F
  nonzero : a≠0 ∨ b≠0

def Line.contains (L : Line F) (v : F×F) : Prop := L.a*v.1+L.b*v.2=L.c

noncomputable def Line.direction (L : Line F) : Option F := by
  classical
  exact if L.b=0 then none else some (-L.a/L.b)

theorem Line.chord (L : Line F) {v w : F×F} (hv : L.contains v) (hw : L.contains w) (ne : v≠w) :
    slope v w=L.direction := by
  classical
  have eq : L.a*(v.1-w.1)+L.b*(v.2-w.2)=0 := by
    dsimp [Line.contains] at hv hw
    linear_combination hv-hw
  by_cases b : L.b=0
  · have a := L.nonzero.resolve_right (not_ne_iff.mpr b)
    have x : v.1=w.1 := by simpa [b,a,sub_eq_zero] using eq
    simp [slope,Line.direction,x,b]
  · have x : v.1≠w.1 := by
      intro h
      exact ne (Prod.ext h (by simpa [h,b,sub_eq_zero] using eq))
    simp only [slope,Line.direction,if_neg x,if_neg b,Option.some.injEq]
    rw [div_eq_div_iff (sub_ne_zero.mpr x) b]
    linear_combination eq

/-- Chords within each piece give one direction, while cross chords cost at most one per pair. -/
theorem two_lines {P : Finset (F×F)} (L K : Line F)
    (h : ∀ v∈P, L.contains v ∨ K.contains v) :
    4*(directions P).card ≤ P.card^2+8 := by
  classical
  let A := P.filter L.contains
  let B := P.filter (fun v => ¬ L.contains v)
  have split := card_filter_add_card_filter_not (s:=P) (p:=L.contains)
  change A.card+B.card=P.card at split
  let crossSlopes := (A ×ˢ B).image (fun e => slope e.1 e.2)
  have sub : directions P ⊆ {L.direction,K.direction} ∪ crossSlopes := by
    intro m hm
    obtain ⟨v,hv,w,hw,ne,rfl⟩ := mem_directions.mp hm
    by_cases lv : L.contains v
    · by_cases lw : L.contains w
      · exact mem_union_left _ (by simp [L.chord lv lw ne])
      · exact mem_union_right _ (mem_image.mpr ⟨(v,w),
          mem_product.mpr ⟨mem_filter.mpr ⟨hv,lv⟩,mem_filter.mpr ⟨hw,lw⟩⟩,rfl⟩)
    · by_cases lw : L.contains w
      · exact mem_union_right _ (mem_image.mpr ⟨(w,v),
          mem_product.mpr ⟨mem_filter.mpr ⟨hw,lw⟩,mem_filter.mpr ⟨hv,lv⟩⟩,slope_swap w v⟩)
      · exact mem_union_left _ (by
          simp [K.chord ((h v hv).resolve_left lv) ((h w hw).resolve_left lw) ne])
  have count := (card_le_card sub).trans (card_union_le ..)
  have two := card_le_two (a:=L.direction) (b:=K.direction)
  have prod : crossSlopes.card ≤ A.card*B.card := card_image_le.trans_eq (card_product ..)
  have ab : 4*A.card*B.card ≤ P.card^2 := by
    rw [←split]
    nlinarith only [sq_nonneg ((A.card:ℤ)-B.card)]
  rw [Nat.mul_assoc] at ab
  omega

end Green33AffineSecants

#print axioms Green33AffineSecants.Line.chord
#print axioms Green33AffineSecants.two_lines
