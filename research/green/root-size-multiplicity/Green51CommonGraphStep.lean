import Green51GraphSplitExtensions

/-! # One new row retains the splits of an entire collection at once -/

open scoped Pointwise

namespace Green51NestedRootSizes

open Finset Green50Downsets Green51OneHoleRoots Green51FibreGraphs Green51BoundaryPairs
open Green51ReciprocalLabels
open scoped Classical Pointwise

theorem pointed_complete {n : ℕ} (hn : 2≤n) :
    ∃ f : Cube (n+2)→Cube n, Complete f ∧ f 0=0 := by
  obtain ⟨g,hg⟩ := cube_complete hn
  let f := fun w => g w+g 0
  refine ⟨f,⟨?_,?_⟩,ZModModule.add_self _⟩
  · intro b
    obtain ⟨w,hw⟩ := hg.1 (b+g 0)
    exact ⟨w,by simp [f,hw,add_assoc,ZModModule.add_self]⟩
  · intro w nw b
    obtain ⟨x,hx⟩ := hg.2 w nw b
    exact ⟨x,by dsimp [f]; rw [add_add_add_comm,ZModModule.add_self,add_zero,hx]⟩

theorem step_with {n k h : ℕ} {f : Cube h→Cube n} (good : Complete f) (at_zero : f 0=0) {B : Finset (Cube n)} {u : Cube n}
    (z : (0:Cube n)∈B) (nz : u≠0) (hole : B+B=univ.erase u) (card : B.card=k) :
    ∃ (B' : Finset (Cube (h+n))) (u' : Cube (h+n)), 0∈B' ∧ u'≠0 ∧
      B'+B'=univ.erase u' ∧ B'.card=k*2^h ∧
      ∀ c d, Split B u c d → Split B' u' c (d*2^h) ∧ Split B' u' (c*2^h) d := by
  let e := (LinearEquiv.ofFinrankEq (R:=ZMod 2) (Cube h×Cube n) (Cube (h+n))
    (by simp [Cube,Module.finrank_prod])).toAddEquiv
  let row := graphLift f B
  have new0 := graphLift_zero at_zero z
  have hole' : row+row=univ.erase (0,u) := lifted_hole f good z hole
  have size : row.card=k*2^h := by
    dsimp only [row]; rw [graphLift_card,card]; simp [Cube]
  have nonzero : ((0:Cube h),u)≠0 := fun eq => nz (congrArg Prod.snd eq)
  refine ⟨row.image e,e (0,u),by simpa using mem_image_of_mem e new0,e.map_ne_zero_iff.mpr nonzero,
    ?_,(card_image_of_injective _ e.injective).trans size,?_⟩
  · rw [←image_add,hole',image_erase e.injective,image_univ_of_surjective e.surjective]
  · intro c d split
    obtain ⟨a,b⟩ := lift_both good at_zero split
    exact ⟨by simpa only [Cube,Fintype.card_fun,ZMod.card,Fintype.card_fin] using split_transport e a,
      by simpa only [Cube,Fintype.card_fun,ZMod.card,Fintype.card_fin] using split_transport e b⟩


theorem common_step {n k : ℕ} (hn : 2≤n) {B : Finset (Cube n)} {u : Cube n}
    (z : (0:Cube n)∈B) (nz : u≠0) (hole : B+B=univ.erase u) (card : B.card=k) :
    ∃ (B' : Finset (Cube ((n+2)+n))) (u' : Cube ((n+2)+n)), 0∈B' ∧ u'≠0 ∧
      B'+B'=univ.erase u' ∧ B'.card=k*2^(n+2) ∧
      ∀ c d, Split B u c d → Split B' u' c (d*2^(n+2)) ∧ Split B' u' (c*2^(n+2)) d := by

  obtain ⟨f,good,zf⟩ := pointed_complete hn
  exact step_with good zf z nz hole card

end Green51NestedRootSizes

#print axioms Green51NestedRootSizes.pointed_complete
#print axioms Green51NestedRootSizes.step_with
#print axioms Green51NestedRootSizes.common_step
