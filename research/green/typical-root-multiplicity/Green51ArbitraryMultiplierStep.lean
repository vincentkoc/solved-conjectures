import Green51PartialSplitExtensions
import Green51PointedPartialCharts

/-! # Lifting all splits on one common row by any sufficiently large multiplier -/

open scoped Pointwise

namespace Green51MultiplicativeRootSizes

open Finset Green50Downsets Green51NestedRootSizes
open scoped Classical Pointwise

theorem multiply_step {n k d : ℕ} (hn : 2≤n) (large : 32*2^n≤d)
    {B : Finset (Cube n)} {u : Cube n} (z : 0∈B) (nz : u≠0) (hole : B+B=univ.erase u)
    (card : B.card=k) :
    ∃ (N : ℕ) (B' : Finset (Cube N)) (u' : Cube N), 2≤N ∧ 0∈B' ∧ u'≠0 ∧
      B'+B'=univ.erase u' ∧ B'.card=k*d ∧ 2^N≤2^n*(2*d) ∧
      ∀ a b, Split B u a b → Split B' u' a (b*d) ∧ Split B' u' (a*d) b := by
  obtain ⟨h,S,f,sz,room,zs,zf,good⟩ := pointed_support hn large
  let e := (LinearEquiv.ofFinrankEq (R:=ZMod 2) (Cube h×Cube n) (Cube (h+n))
    (by simp [Cube,Module.finrank_prod])).toAddEquiv
  let row := tube S f B
  have zz := tube_zero zs zf z
  have hole' : row+row=univ.erase (0,u) := tube_hole ⟨0,zs⟩ good z hole
  have size : row.card=k*d := by dsimp only [row]; rw [tube_card,sz,card]
  have nonzero : ((0:Cube h),u)≠0 := fun eq => nz (congrArg Prod.snd eq)
  refine ⟨h+n,row.image e,e (0,u),by omega,by simpa using mem_image_of_mem e zz,
    e.map_ne_zero_iff.mpr nonzero,?_,(card_image_of_injective _ e.injective).trans size,by rw [pow_add,mul_comm]; exact Nat.mul_le_mul_left _ room.le,?_⟩
  · rw [←image_add,hole',image_erase e.injective,image_univ_of_surjective e.surjective]
  · intro a b split
    obtain ⟨p,q⟩ := tube_both zs zf good split
    exact ⟨by simpa only [sz] using split_transport e p,by simpa only [sz] using split_transport e q⟩

end Green51MultiplicativeRootSizes

#print axioms Green51MultiplicativeRootSizes.multiply_step
