import Green51DenseAlternativeRows
import Green51RankThreeGraphRoots

/-! # A lower count at the same dense slice from maps to the binary cube -/

open scoped Pointwise

namespace Green51ExceptionalRoots
open Green51OneHoleRoots Finset
open scoped Classical Pointwise
variable (W : Type*) [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W]

theorem dense_lower (hw : 1<Fintype.card W) :
    let m := Fintype.card W
    8^m≤(irregularRows (W×Tri) (4*m)).card+8*7^m+(m*8)*56^(m/2) := by
  dsimp only
  have card8 : Fintype.card Tri=8 := by simp [Tri,Fintype.card_prod,ZMod.card]
  have a := incomplete_budget (W:=W) (V:=Tri)
  have b := graph_count fourSites four_hole.2.1 (by decide : ((1,1,1):Tri)≠0) four_hole.2.2
    (show 1<fourSites.card by rw [four_hole.1]; decide) hw
  rw [four_hole.1] at b
  rw [card8] at a
  exact a.trans (by gcongr)

end Green51ExceptionalRoots

#print axioms Green51ExceptionalRoots.dense_lower
