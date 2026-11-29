import Erdos722MaximalMotionFactorization

/-! # Three-site interpolation over the binary affine cube -/
namespace Erdos722.MaximalMotions
open Finset FourPoint
open scoped Classical
noncomputable section
variable {d : ℕ}

private def AffineBit (f : Cube d → ZMod 2) := ∀ x y z, f (x+y+z)=f x+f y+f z

private theorem zero_at (x y : Cube d) (h : x≠y) :
    ∃ f : Cube d → ZMod 2, AffineBit f ∧ f x=0 ∧ f y=1 := by
  obtain ⟨j,hj⟩ : ∃ j, x j≠y j := by by_contra! eq; exact h (funext eq)
  let f (z : Cube d) := z j+x j
  refine ⟨f,fun a b c => ?_,CharTwo.add_self_eq_zero _,?_⟩
  · exact (show ∀ a b c k : ZMod 2, a+b+c+k=(a+k)+(b+k)+(c+k) by decide) _ _ _ _
  · exact (show ∀ a b : ZMod 2, a≠b → b+a=1 by decide) _ _ hj

/-- An affine bit separates one point from two other distinct binary points. -/
private theorem isolate (x y z : Cube d) (xy : x≠y) (xz : x≠z) :
    ∃ f : Cube d → ZMod 2, AffineBit f ∧ f x=1 ∧ f y=0 ∧ f z=0 := by
  obtain ⟨f,hf,fx,fy⟩ := zero_at x y xy
  obtain ⟨g,hg,gx,gz⟩ := zero_at x z xz
  have complement (l : Cube d → ZMod 2) (hl : AffineBit l) : AffineBit (fun q => 1+l q) := by
    intro a b c
    change 1+l (a+b+c)=_
    rw [hl]
    exact (show ∀ a b c : ZMod 2, 1+(a+b+c)=1+a+(1+b)+(1+c) by decide) _ _ _
  have classify := (show ∀ v : ZMod 2, v=0 ∨ v=1 by decide)
  rcases classify (f z) with fz|fz
  · rcases classify (g y) with gy|gy
    · let l (q : Cube d) := f q+g q
      have hl : AffineBit l := by
        intro a b c
        change f (a+b+c)+g (a+b+c)=_
        rw [hf,hg]
        dsimp only [l]
        ac_rfl
      exact ⟨_,complement l hl,by simp [l,fx,gx],by simp [l,fy,gy,CharTwo.add_self_eq_zero],
        by simp [l,fz,gz,CharTwo.add_self_eq_zero]⟩
    · exact ⟨_,complement g hg,by simp [gx],by rw [gy]; decide,by rw [gz]; decide⟩
  · exact ⟨_,complement f hf,by simp [fx],by rw [fy]; decide,by rw [fz]; decide⟩

theorem affine_three_sites {x y z : Cube d} (xy : x≠y) (xz : x≠z) (yz : y≠z) (a b c : Fibre) :
    ∃ u, Offset (cubeRule d) u ∧ u x=a ∧ u y=b ∧ u z=c := by
  obtain ⟨f,hf,fx,fy,fz⟩ := isolate x y z xy xz
  obtain ⟨g,hg,gy,gx,gz⟩ := isolate y x z xy.symm yz
  obtain ⟨h,hh,hz,hx,hy⟩ := isolate z x y xz.symm yz.symm
  let u (v : Cube d) := f v • a+g v • b+h v • c
  refine ⟨u,?_,by simp [u,fx,gx,hx],by simp [u,fy,gy,hy],by simp [u,fz,gz,hz]⟩
  intro i j k
  change f (i+j+k) • a+g (i+j+k) • b+h (i+j+k) • c=_
  simp only [hf i j k,hg i j k,hh i j k,add_smul,u]
  ac_rfl

#print axioms affine_three_sites
end
end Erdos722.MaximalMotions
