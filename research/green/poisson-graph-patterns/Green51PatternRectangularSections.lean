import Green51PatternCoordinateSwap

/-! # Rectangles of admissible labels after fixing all other vertices -/

open scoped Pointwise

open Finset
namespace Green51PoissonPatternCounts
open scoped Classical
variable {I X : Type*} [LinearOrder I] [Fintype X]

def accepts (E : Finset (I×I)) (R : I×I→X→X→Prop) (f : I→X) : Prop :=
  ∀ e∈E,R e (f e.1) (f e.2)

noncomputable def left_choices (E : Finset (I×I)) (R : I×I→X→X→Prop)
    (f : I→X) (i j : I) : Finset X :=
  univ.filter fun x => ∃ y,accepts E R (put f i j x y)

noncomputable def right_choices (E : Finset (I×I)) (R : I×I→X→X→Prop)
    (f : I→X) (i j : I) : Finset X :=
  univ.filter fun y => ∃ x,accepts E R (put f i j x y)

theorem section_rect (E : Finset (I×I)) (R : I×I→X→X→Prop) (f : I→X) {i j : I}
    (ordered : ∀ e∈E,e.1<e.2) (lt : i<j) (absent : (i,j)∉E) (x y : X) :
    accepts E R (put f i j x y) ↔ x∈left_choices E R f i j ∧ y∈right_choices E R f i j := by
  classical
  simp only [left_choices,right_choices,mem_filter,mem_univ,true_and]
  constructor
  · intro h;exact ⟨⟨y,h⟩,⟨x,h⟩⟩
  · rintro ⟨⟨v,hv⟩,⟨u,hu⟩⟩ e he
    by_cases h : e.1=j ∨ e.2=j
    · have hi : e.1≠i ∧ e.2≠i := by
        obtain ⟨a,b⟩ := e
        change a=j ∨ b=j at h
        have ab := ordered (a,b) he
        change a<b at ab
        change a≠i ∧ b≠i
        rcases h with rfl|rfl
        · exact ⟨lt.ne', (lt_trans lt ab).ne'⟩
        · exact ⟨fun eq => absent (eq ▸ he),lt.ne'⟩
      simpa only [put,if_neg hi.1,if_neg hi.2] using hu e he
    · push_neg at h
      simpa only [put,if_neg h.1,if_neg h.2] using hv e he

end Green51PoissonPatternCounts

#print axioms Green51PoissonPatternCounts.accepts
#print axioms Green51PoissonPatternCounts.left_choices
#print axioms Green51PoissonPatternCounts.right_choices
#print axioms Green51PoissonPatternCounts.section_rect
