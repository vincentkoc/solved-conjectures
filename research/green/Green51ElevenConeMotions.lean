import Green51ElevenCone

/-! # Extending affine motions to the cone -/

open Finset Green50Downsets
namespace Green51ElevenCone
local notation "F" => ZMod 2
abbrev Motion (V : Type*) [AddCommGroup V] [Module F V] := (V ≃ₗ[F] V) × V
def act {V : Type*} [AddCommGroup V] [Module F V] (g : Motion V) (x : V) : V := g.1 x+g.2
def split : (F × Base) ≃ₗ[F] Ambient := Fin.consLinearEquiv (n:=11) F (fun _ => F)

def triangular (g : Motion Base) : F × Base →ₗ[F] F × Base :=
  let f := LinearMap.fst F F Base
  f.prod ((g.1.toLinearMap.comp (LinearMap.snd F F Base))+f.smulRight g.2)

theorem triangular_injective (g : Motion Base) : Function.Injective (triangular g) := by
  intro x y eq
  have h := congrArg (fun z : F × Base => z.1) eq
  change x.1=y.1 at h
  have h2 := congrArg (fun z : F × Base => z.2) eq
  change g.1 x.2+x.1 • g.2=g.1 y.2+y.1 • g.2 at h2
  rw [h] at h2
  exact Prod.ext h (g.1.injective (add_right_cancel h2))

noncomputable def extend (g : Motion Base) : Motion Ambient :=
  let h := triangular_injective g
  let e := LinearEquiv.ofBijective (triangular g) ⟨h,Finite.surjective_of_injective h⟩
  ⟨(split.symm.trans e).trans split,embed g.2⟩

theorem extend_base (g : Motion Base) (x : Base) : act (extend g) (embed x)=embed (act g x) := by
  apply split.symm.injective
  change split.symm (split ((triangular g) (0,x))+split (0,g.2))=(0,act g x)
  simp [triangular,act]

theorem extend_apex (g : Motion Base) : act (extend g) apex=apex := by
  apply split.symm.injective
  change split.symm (split ((triangular g) (1,0))+split (0,g.2))=(1,0)
  simp [triangular,ZModModule.add_self]

theorem extend_injective : Function.Injective extend := by
  intro g h eq
  have all (x : Base) : act g x=act h x := embed.injective (by
    rw [←extend_base,eq,extend_base])
  have tr : g.2=h.2 := by simpa [act] using all 0
  refine Prod.ext (LinearEquiv.ext (fun x => ?_)) tr
  exact add_right_cancel (show g.1 x+h.2=h.1 x+h.2 by simpa only [act,tr] using all x)

end Green51ElevenCone
#print axioms Green51ElevenCone.extend_base
#print axioms Green51ElevenCone.extend_apex
#print axioms Green51ElevenCone.extend_injective
