import Green53SingleBallPairBudget

/-! # Individual capacity can fail to suffice for repeated bases -/

open scoped Pointwise

open Finset Green53BasisHoles Green53PairedComplements
namespace Green53ExactMedianCaps

theorem repeated_frame_counterexample :
    ∃ (b : Fin 2 → Frame 3) (c : Fin 2 → Cube 3) (y : Cube 3),
    (∀ i,4≤3+(zeros (b i y)).card) ∧ ¬(witnesses b c y 1).Nonempty := by
  let b (_ : Fin 2) : Frame 3 := LinearEquiv.refl _ _
  let c (i : Fin 2) (j : Fin 3) : ZMod 2 := if i=1 ∧ j=0 then 1 else 0
  let y (j : Fin 3) : ZMod 2 := if j=1 then 1 else 0
  refine ⟨b,c,y,?_,?_⟩
  · intro i
    change 4≤3+(zeros (fun j : Fin 3 => if j=1 then 1 else 0)).card
    decide +kernel
  · rintro ⟨x,hx⟩
    have bad : ∀ x : Cube 3, ¬(∀ i : Fin 2, 1<hammingDist x (c i) ∧ 1<hammingDist (x+y) (c i)) := by
      dsimp [c,y]
      decide +kernel
    exact bad x (mem_filter.mp hx).2

end Green53ExactMedianCaps

#print axioms Green53ExactMedianCaps.repeated_frame_counterexample
