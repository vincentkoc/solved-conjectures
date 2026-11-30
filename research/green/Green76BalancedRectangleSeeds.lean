import Green76FourRayNetGap
import Green76StrongNetExcess

/-! Calibrate an arbitrary strong obstruction by two four-ray configurations. -/

namespace Green76BalancedRectangleSeeds

open Finset Green76 Green76TranslatedRectangleNets Green76DiagonalNetSums
  Green76StrongNetExcess Green76LinearAuxiliarySites

/-- At every threshold at least two there is an even-sized input with a
weak net strictly below half and a penalized lower bound strictly above half. -/
theorem balanced (noStrong : StrongObstruction) {k : ℕ} (hk : 2 ≤ k) :
    ∃ b : ℕ, 2 ≤ b ∧ Block k b (2*b) (b+1) (b-1) := by
  rcases eq_or_lt_of_le hk with e|gt
  · subst k
    exact ⟨2,by decide,Green76FourRayNetGap.block (s := 1) (by decide) (by decide) (by decide)⟩
  · let s := k-1
    have hs : 2 ≤ s := by dsimp [s]; omega
    have small : s < k := by dsimp [s]; omega
    have large : k ≤ 2*s := by dsimp [s]; omega
    have pos : 0 < k := by omega
    obtain ⟨A,excess⟩ := realize noStrong pos (8*s-10) (by omega)
    let v := minimum k A
    have ca : A.card + (8*s-10) = 2*v := excess
    obtain ⟨Y,subY,size,hit⟩ := optimal pos A
    have H : Block k (v+5) A.card v v :=
      of_strong A (by omega) (fun _ sub h => minimal sub h) ⟨Y,size.le,hit⟩
    have D := Green76FourRayNetGap.block (c := v+5) small large (by omega)
    have glued := combine (combine H D) D
    refine ⟨v+5,by omega,?_⟩
    convert glued using 1 <;> omega

end Green76BalancedRectangleSeeds

#print axioms Green76BalancedRectangleSeeds.balanced
