import Green51RootedLineWitnesses

/-! # Counting collisions between independently translated lines -/

open scoped Pointwise

open Finset
open scoped Classical Pointwise

namespace Green51SharedLines

variable {Q K : Type*} [AddCommGroup Q] [DecidableEq Q] [Fintype Q]
    [Field K] [DecidableEq K] [Fintype K]

noncomputable def leftMoves {A B : Finset K} (full : A+B=univ) (j : Q) (x : K) (d : Q × K) :
    Finset (Kˣ × (Q → K)) :=
  if j=d.1 then ∅ else univ.filter fun p => p.2 d.1 ∈
    offsets B (p.1 : K) (leftValue full p.1 (p.2 j) x+d.2)

noncomputable def rightMoves {A B : Finset K} (full : A+B=univ) (j : Q) (x : K) (d : Q × K) :
    Finset (Kˣ × (Q → K)) :=
  univ.filter fun p => p.2 (j+d.1) ∈
    offsets B (p.1 : K) (x-leftValue full p.1 (p.2 j) x+d.2)

theorem left_move_budget {A B : Finset K} (full : A+B=univ) (j : Q) (x : K) (d : Q × K) :
    (leftMoves full j x d).card*Fintype.card K ≤ Fintype.card Kˣ*(B.card*Fintype.card (Q → K)) := by
  classical
  by_cases eq : j=d.1
  · simp [leftMoves,eq]
  · rw [leftMoves,if_neg eq]
    exact uniform_coordinate eq (fun s : Kˣ => fun t => offsets B (s : K) (leftValue full s t x+d.2))
      B.card (fun _ _ => card_image_le)

theorem right_move_budget {A B : Finset K} (full : A+B=univ) (j : Q) (x : K) (d : Q × K)
    (nz : d.1≠0) :
    (rightMoves full j x d).card*Fintype.card K ≤ Fintype.card Kˣ*(B.card*Fintype.card (Q → K)) := by
  have ne : j≠j+d.1 := by
    intro eq
    exact nz (add_left_cancel (show j+d.1=j+0 by rw [add_zero];exact eq.symm))
  exact uniform_coordinate ne
    (fun s : Kˣ => fun t => offsets B (s : K) (x-leftValue full s t x+d.2))
    B.card (fun _ _ => card_image_le)

end Green51SharedLines

#print axioms Green51SharedLines.left_move_budget
#print axioms Green51SharedLines.right_move_budget
