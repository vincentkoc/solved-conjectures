import Erdos722OrderedQuotientFrames

/-! # Count of four-row obstructions for a maximal point group -/
namespace Erdos722.IndexFourMotions
open Equiv Finset QuadCompletion FourPoint MaximalMotions IndexTwoMotions
open scoped Classical
noncomputable section
variable {d : ℕ}

def frames (d : ℕ) := (univ : Finset (Rows d)).filter (fun m => LinearIndependent (ZMod 2) m)

theorem frames_card (hd : 3≤d) : (frames d).card=
    (2^(d+1)-1)*(2^(d+1)-2)*(2^(d+1)-4)*(2^(d+1)-8) := by
  simpa only [frames,Nat.card_eq_fintype_card,Fintype.card_subtype] using independent_count hd

def forbiddenFamily (g : Gauge d) := (frames d).image fun m => jointCut g (coordinatePair m)

theorem frame_surjective {m : Rows d} (hi : LinearIndependent (ZMod 2) m) :
    Function.Surjective (coordinatePair m) := by
  intro y
  obtain ⟨v,h⟩ := direction_onto (coordinatePair m) (rows_realized hi) (w:=(1,0)) (by decide) y
  exact ⟨_,h⟩

#print axioms frames_card
#print axioms frame_surjective
end
end Erdos722.IndexFourMotions
