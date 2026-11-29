import Green33ParabolicDirectionLabels

/-! An additive covering set in an elementary abelian two-group supplies
all projective directions in a binary plane with one extra point. -/

open Finset Green33Hyperbola Green33AffineSecants
open scoped Classical

namespace Green33BinaryDirections

variable {F : Type*} [Field F] [CharP F 2]

/-- Nonzero syndromes represented by an unordered pair of distinct parameters. -/
def CoversNonzero {G : Type*} [AddZeroClass G] (S : Finset G) : Prop :=
  ∀ h : G, h≠0 → ∃ a∈S, ∃ b∈S, a≠b ∧ a+b=h

private def parabola (x : F) : F×F := (x,x^2)

omit [CharP F 2] in
private theorem parabola_injective : Function.Injective (parabola : F → F×F) :=
  fun _ _ h => congrArg Prod.fst h

/-- All nonzero directions come from the parabola. The corner at (a,b²)
gives the horizontal through (b,b²) and the vertical through (a,a²). -/
theorem one_corner (S : Finset F) (cover : CoversNonzero S) :
    ∃ P : Finset (F×F), P.card=S.card+1 ∧ AllDirections P ∧
      (P.filter (fun w => w.2≠w.1^2)).card=1 := by
  classical
  obtain ⟨u,hu,v,hv,ne,_⟩ := cover 1 one_ne_zero
  let Q := S.image parabola
  let z : F×F := (u,v^2)
  let P := insert z Q
  have sqne : u^2≠v^2 := by
    intro eq
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with h|h
    · exact ne h
    · exact ne (by simpa only [CharTwo.neg_eq] using h)
  have out : z∉Q := by
    intro hz
    obtain ⟨x,hx,eq⟩ := mem_image.mp hz
    have a : x=u := congrArg Prod.fst eq
    exact sqne (a ▸ (show x^2=v^2 from congrArg Prod.snd eq))
  have inside {a : F} (ha : a∈S) : parabola a ∈ P :=
    mem_insert_of_mem (mem_image_of_mem _ ha)
  have corner : z∈P := mem_insert_self ..
  refine ⟨P,?_,⟨?_,?_⟩,?_⟩
  · rw [show P=insert z Q from rfl,card_insert_of_notMem out,card_image_of_injective _ parabola_injective]
  · intro m
    by_cases h : m=0
    · subst m
      exact ⟨z,corner,parabola v,inside hv,ne,by simp [z,parabola]⟩
    obtain ⟨a,ha,b,hb,n,hs⟩ := cover m h
    exact ⟨parabola a,inside ha,parabola b,inside hb,n,by simp only [parabola,←hs];ring⟩
  · exact ⟨parabola u,inside hu,z,corner,rfl,sqne⟩
  · have exc : P.filter (fun w => w.2≠w.1^2)={z} := by
      ext w
      constructor
      · intro hw
        obtain ⟨inP,off⟩ := mem_filter.mp hw
        rcases mem_insert.mp inP with rfl|inQ
        · simp
        obtain ⟨a,_,rfl⟩ := mem_image.mp inQ
        exact (off rfl).elim
      · intro hw
        obtain rfl := mem_singleton.mp hw
        exact mem_filter.mpr ⟨corner,Ne.symm sqne⟩
    rw [exc,card_singleton]

end Green33BinaryDirections

#print axioms Green33BinaryDirections.one_corner
