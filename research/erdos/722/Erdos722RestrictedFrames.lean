import Erdos722FramesByRange

/-! # Counting frames whose ranges satisfy a prescribed condition -/
namespace Erdos722.SlopeCensus
open Module
noncomputable section

variable {U V : Type*} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
variable [Finite U] [Finite V]

def chosenRange (Q : Submodule F V → Prop) (f : {f : Frame U V // Q f.1.range}) :
    {W : Grass V (finrank F U) // Q W.1} := ⟨frameRange f.1,f.2⟩

def forgetRangeProof (Q : Submodule F V → Prop) (W : {W : Grass V (finrank F U) // Q W.1}) :
    {z // chosenRange Q z=W} ≃ {f : Frame U V // frameRange f=W.1} where
  toFun z := ⟨z.1.1,congrArg Subtype.val z.2⟩
  invFun f := ⟨⟨f.1,by change Q (frameRange f.1).1;rw [f.2];exact W.2⟩,Subtype.ext f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem chosen_frame_count (Q : Submodule F V → Prop) :
    Nat.card {f : Frame U V // Q f.1.range} =
      Nat.card {W : Grass V (finrank F U) // Q W.1}*basisCount (finrank F U) := by
  apply uniform_fibres (chosenRange Q)
  intro W
  rw [Nat.card_congr ((forgetRangeProof Q W).trans (rangeFibre W.1)),frame_card_all,W.1.2]
  rfl

#print axioms chosen_frame_count
end
end Erdos722.SlopeCensus
