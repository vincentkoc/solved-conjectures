import Erdos722PointedGraphDesign

/-! The shifts and the reversal on the Suzuki–Tits graph give a rank-three
design by the pointed plane-section criterion. -/
namespace Erdos722.OvoidSections
open Finset
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]

theorem reversible_design (N : K → K → K) (s : K → K)
    (nz : ∀ x y,N x y=0 ↔ x=0 ∧ y=0)
    (rev : ∀ x y,N x y≠0 → N (y/N x y) (x/N x y)=(N x y)⁻¹)
    (sh : ∀ a b,∃ l j t,∀ x y,N (x+a) (y+b+s a*x)=N x y+l*x+j*y+t) :
    (design N).IsBlockDesign 3 (Fintype.card K+1) := by
  apply three_cover
  rintro (_|⟨x,y⟩)
  · exact ⟨Equiv.refl _,rfl,fun c u v w ↦ ⟨c,u,v,w,fun _ ↦ Iff.rfl⟩⟩
  · let a := -x
    let b := -y-s a*x
    let g := shifting a b (s a)
    let f := reversing N nz rev
    have gz : g (some (x,y))=some (0,0) := by
      change some (x+a,y+b+s a*x)=some (0,0)
      dsimp [a,b]
      congr 2 <;> ring
    have fz : f (some (0,0))=none := by
      change reversePoint N (some (0,0))=none
      simp [reversePoint,(nz 0 0).mpr ⟨rfl,rfl⟩]
    obtain ⟨l,j,t,hs⟩ := sh a b
    have hg : pullsPlanes N g := fun c u v w ↦ ⟨_,_,_,_,shifted_plane N a b (s a) l j t hs c u v w⟩
    have hf : pullsPlanes N f := fun c u v w ↦ ⟨_,_,_,_,reverse_plane N nz rev c u v w⟩
    exact ⟨g.trans f,(congrArg f gz).trans fz,pulls_trans hg hf⟩

theorem suzuki_design [CharP K 2] (θ : K →+* K) (sq : ∀ x,θ (θ x)=x^2) :
    (design (titsNorm θ)).IsBlockDesign 3 (Fintype.card K+1) := by
  exact reversible_design (titsNorm θ) θ (tits_zero θ sq) (fun _ _ h ↦ tits_reversal θ sq h)
    (fun a b ↦ ⟨b+a*θ a,a,titsNorm θ a b,tits_shift θ sq a b⟩)

#print axioms reversible_design
#print axioms suzuki_design
end Erdos722.OvoidSections
