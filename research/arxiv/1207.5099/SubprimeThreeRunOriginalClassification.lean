import SubprimeThreeRunCatalogue
import SubprimeThreeRunKnownCycles
import SubprimeThreeRunLength9
import SubprimeThreeRunLength10
import SubprimeThreeRunLength11
import SubprimeThreeRunLength12
import SubprimeThreeRunLength13
import SubprimeThreeRunLength14
import SubprimeThreeRunLength15
import SubprimeThreeRunLength16
import SubprimeThreeRunLength17
import SubprimeThreeRunLength18

/-! Exhaustion of the original three-run cycles through return length 18, without a height bound. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».ThreeRun

open TwoRun

private def rows : List CheckedShape :=
  [⟨1,1,1,sound_of_checked shape_1_1_1⟩,
   ⟨1,1,2,sound_of_checked shape_1_1_2⟩,
   ⟨1,1,3,sound_of_checked shape_1_1_3⟩,
   ⟨1,2,2,sound_of_checked shape_1_2_2⟩,
   ⟨1,1,4,certified_1_1_4⟩,
   ⟨1,2,3,certified_1_2_3⟩,
   ⟨1,3,2,certified_1_3_2⟩,
   ⟨2,2,2,certified_2_2_2⟩,
   ⟨1,1,5,sound_of_checked shape_1_1_5⟩,
   ⟨1,2,4,certified_1_2_4⟩,
   ⟨1,3,3,certified_1_3_3⟩,
   ⟨1,4,2,certified_1_4_2⟩,
   ⟨2,2,3,certified_2_2_3⟩,
   ⟨1,1,6,certified_1_1_6⟩,
   ⟨1,2,5,certified_1_2_5⟩,
   ⟨1,3,4,certified_1_3_4⟩,
   ⟨1,4,3,certified_1_4_3⟩,
   ⟨1,5,2,certified_1_5_2⟩,
   ⟨2,2,4,certified_2_2_4⟩,
   ⟨2,3,3,certified_2_3_3⟩,
   ⟨1,1,7,certified_1_1_7⟩,
   ⟨1,2,6,certified_1_2_6⟩,
   ⟨1,3,5,certified_1_3_5⟩,
   ⟨1,4,4,certified_1_4_4⟩,
   ⟨1,5,3,certified_1_5_3⟩,
   ⟨1,6,2,certified_1_6_2⟩,
   ⟨2,2,5,certified_2_2_5⟩,
   ⟨2,3,4,certified_2_3_4⟩,
   ⟨2,4,3,certified_2_4_3⟩,
   ⟨3,3,3,certified_3_3_3⟩,
   ⟨1,1,8,certified_1_1_8⟩,
   ⟨1,2,7,certified_1_2_7⟩,
   ⟨1,3,6,certified_1_3_6⟩,
   ⟨1,4,5,certified_1_4_5⟩,
   ⟨1,5,4,certified_1_5_4⟩,
   ⟨1,6,3,certified_1_6_3⟩,
   ⟨1,7,2,certified_1_7_2⟩,
   ⟨2,2,6,certified_2_2_6⟩,
   ⟨2,3,5,certified_2_3_5⟩,
   ⟨2,4,4,certified_2_4_4⟩,
   ⟨2,5,3,certified_2_5_3⟩,
   ⟨3,3,4,certified_3_3_4⟩,
   ⟨1,1,9,certified_1_1_9⟩,
   ⟨1,2,8,certified_1_2_8⟩,
   ⟨1,3,7,certified_1_3_7⟩,
   ⟨1,4,6,certified_1_4_6⟩,
   ⟨1,5,5,certified_1_5_5⟩,
   ⟨1,6,4,certified_1_6_4⟩,
   ⟨1,7,3,certified_1_7_3⟩,
   ⟨1,8,2,certified_1_8_2⟩,
   ⟨2,2,7,certified_2_2_7⟩,
   ⟨2,3,6,certified_2_3_6⟩,
   ⟨2,4,5,certified_2_4_5⟩,
   ⟨2,5,4,certified_2_5_4⟩,
   ⟨2,6,3,certified_2_6_3⟩,
   ⟨3,3,5,certified_3_3_5⟩,
   ⟨3,4,4,certified_3_4_4⟩,
   ⟨1,1,10,certified_1_1_10⟩,
   ⟨1,2,9,certified_1_2_9⟩,
   ⟨1,3,8,certified_1_3_8⟩,
   ⟨1,4,7,certified_1_4_7⟩,
   ⟨1,5,6,certified_1_5_6⟩,
   ⟨1,6,5,certified_1_6_5⟩,
   ⟨1,7,4,certified_1_7_4⟩,
   ⟨1,8,3,certified_1_8_3⟩,
   ⟨1,9,2,certified_1_9_2⟩,
   ⟨2,2,8,certified_2_2_8⟩,
   ⟨2,3,7,certified_2_3_7⟩,
   ⟨2,4,6,certified_2_4_6⟩,
   ⟨2,5,5,certified_2_5_5⟩,
   ⟨2,6,4,certified_2_6_4⟩,
   ⟨2,7,3,certified_2_7_3⟩,
   ⟨3,3,6,certified_3_3_6⟩,
   ⟨3,4,5,certified_3_4_5⟩,
   ⟨3,5,4,certified_3_5_4⟩,
   ⟨4,4,4,certified_4_4_4⟩]

private theorem representatives (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a+b+c+6 ≤ 18) : Covered a b c := by
  have tested : ∀ a b c : Fin 11, 0 < a.val → 0 < b.val → 0 < c.val →
      a.val+b.val+c.val+6 ≤ 18 → ContainsRotation (rows.map CheckedShape.triple) a b c := by
    decide +kernel
  exact covered_of_mem (tested ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ ha hb hc h)

/-- A positive nonfixed return through the stated length has three even entries exactly
when it is one of the two published cycles, up to rotation. -/
theorem original_three_run (x y L : ℕ) (hx : 0 < x) (hy : 0 < y)
    (hL : 0 < L) (hmax : L ≤ 18) (hr : (step^[L]) (x,y) = (x,y))
    (nf : step (x,y) ≠ (x,y)) :
    ((Finset.range L).filter (fun i => Even (((step^[i]) (x,y)).2))).card = 3 ↔
      (L=10 ∧ ∃ i < 10, (step^[i]) (127,509) = (x,y)) ∨
      (L=11 ∧ ∃ i < 11, (step^[i]) (37,199) = (x,y)) := by
  constructor
  · intro he
    exact (known_iff L _).mp
      (classification_of_cover representatives ⟨hx,hy⟩ hL hmax hr nf he)
  · intro h
    exact (given_cycles ((known_iff L _).mpr h)).2.2.2.1

end Arxiv.«1207.5099».ThreeRun

#print axioms Arxiv.«1207.5099».ThreeRun.original_three_run
