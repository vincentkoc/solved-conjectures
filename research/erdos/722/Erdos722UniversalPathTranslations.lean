import Erdos722PathTransportRoot
import Erdos722NormalizedStarFrames

/-! # Every point isomorphism for the rigid path matching is a fibre translation -/
namespace Erdos722.PathTransport
open Equiv Finset QuadCompletion FourPoint QuadSwitch AffineStar
noncomputable section
variable {I : Type*} [DecidableEq I] [Fintype I] {Q : Rule I} {M : Matching I}
variable {P T : Rule (I × Fibre)} {e : Perm (I × Fibre)}

omit [DecidableEq I] [Fintype I] in
theorem local_colours (src : Compatible Q M P) (dst : Compatible Q M T)
    (c : FibreMap Q P T e) :
    ∃ s : I → Colour, ∀ i j, s j*M.transport i j=M.transport (c.base i) (c.base j)*s i := by
  choose s lin using fun i => affine_fibre (c.fibre i)
  refine ⟨s,?_⟩
  intro i j
  apply move_faithful
  intro x
  have commute := c.commutes (i,0) (i,x) (j,0)
  rw [src.pair,c.point,c.point,c.point,c.point,dst.pair] at commute
  have pair : c.fibre j (move (M.transport i j) x)=
      c.fibre j 0+move (M.transport (c.base i) (c.base j)) (c.fibre i 0+c.fibre i x) := by
    simpa only [zero_add] using congrArg Prod.snd commute
  have cancel (a b : Fibre) : a+(b+a)=b := (show ∀ a b : Fibre, a+(b+a)=b by decide +kernel) a b
  rw [lin j _,lin i x,cancel,add_comm (c.fibre j 0)] at pair
  simpa only [move_product] using add_right_cancel pair

/-- The complete transversal systems on the base blocks may be chosen arbitrarily.
Only projection, repeated-fibre completion and the parity-check hypotheses enter. -/
theorem all_path_isomorphisms {m : ℕ} (coord : I ≃ Fin (m+4)) (large : 7≤m+4)
    (src : Compatible Q (pathMatching coord) P) (dst : Compatible Q (pathMatching coord) T)
    (hyp : FibreHypotheses Q (pathMatching coord))
    (iso : e.finsetCongr.finsetCongr P.blocks=T.blocks) : ∃ t : I → Fibre, e=pointForm 1 1 t := by
  obtain ⟨c⟩ := fibreMap_exists src dst hyp e iso
  obtain ⟨col,law⟩ := local_colours src dst c
  let b := coord.permCongr c.base
  let z : Fin (m+4) := ⟨0,by omega⟩
  have gauge (i j : Fin (m+4)) : col (coord.symm j)*pathColour i.val j.val=
      pathColour (b i).val (b j).val*col (coord.symm i) := by
    simpa only [pathMatching,b,Equiv.permCongr_apply,Equiv.apply_symm_apply] using law (coord.symm i) (coord.symm j)
  have fixed := fixed_root large b (fun j => col (coord.symm j)) gauge
  let o := coord.symm z
  have root : c.base o=o := by
    apply coord.injective
    simpa only [o,b,Equiv.permCongr_apply,Equiv.apply_symm_apply] using (show b z=z from fixed)
  obtain ⟨s,frame,lin⟩ := normalized_frame src dst c o (path_star coord) (by rw [root]; exact path_star coord)
  have one := path_frame_trivial coord Q ⟨(c.base,s),c.projects,frame⟩
  obtain ⟨hb,hs⟩ := Prod.mk.inj (show (c.base,s)=(1,1) from congrArg Subtype.val one)
  refine ⟨fun i => c.fibre i 0,Equiv.ext ?_⟩
  rintro ⟨i,x⟩
  rw [c.point,lin,hb,hs]
  rfl

#print axioms local_colours
#print axioms all_path_isomorphisms
end
end Erdos722.PathTransport
