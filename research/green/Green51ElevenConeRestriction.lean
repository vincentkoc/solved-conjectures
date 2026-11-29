import Green51ElevenConeMotions
import Green51ElevenConeDescent

/-! # Restricting cone motions to the base layer -/

open Finset Green50Downsets
namespace Green51ElevenCone
local notation "F" => ZMod 2

def tail : Ambient →ₗ[F] Base := (LinearMap.snd F F Base).comp split.symm.toLinearMap

theorem parts (y : Ambient) : y=y 0 • apex + embed (tail y) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change y 0=y 0*1+0
    simp
  · change y j.succ=y 0*0+y j.succ
    simp

theorem motion_ext {a b : Motion Ambient} (atApex : act a apex=act b apex)
    (onBase : ∀ x,act a (embed x)=act b (embed x)) : a=b := by
  have tr : a.2=b.2 := by
    have eq := onBase 0
    simpa only [act,show embed (0:Base)=0 from layerLinear.map_zero,map_zero,zero_add] using eq
  have top : a.1 apex=b.1 apex := add_right_cancel (by simpa only [act,tr] using atApex)
  have bottom (x : Base) : a.1 (embed x)=b.1 (embed x) :=
    add_right_cancel (by simpa only [act,tr] using onBase x)
  refine Prod.ext (LinearEquiv.ext (fun x => ?_)) tr
  conv_lhs => rw [parts x]
  conv_rhs => rw [parts x]
  simp only [map_add,map_smul,top,bottom]

theorem layer_motion {B : Finset Base} (zero : 0∈B) (axes : ∀ i,Pi.single i 1∈B)
    (a : Motion Ambient) (stable : (B.map embed).image (act a)=B.map embed) :
    ∃ h : Motion Base,∀ x,act a (embed x)=embed (act h x) := by
  have first (x : Base) (hx : x∈B) : act a (embed x) 0=0 := by
    have hit := stable ▸ mem_image_of_mem (act a) (mem_map_of_mem embed hx)
    obtain ⟨b,_,eq⟩ := mem_map.mp hit
    exact congrFun eq.symm 0
  have tr : a.2 0=0 := by
    have eq := first 0 zero
    simpa only [act,show embed (0:Base)=0 from layerLinear.map_zero,map_zero,zero_add] using eq
  let top : Base →ₗ[F] F := (LinearMap.proj 0).comp (a.1.toLinearMap.comp layerLinear)
  have vanish : top=0 := by
    apply (Pi.basisFun F (Fin 11)).ext
    intro i
    rw [Pi.basisFun_apply]
    change a.1 (embed (Pi.single i 1)) 0=0
    have eq := first (Pi.single i 1) (axes i)
    change a.1 (embed (Pi.single i 1)) 0+a.2 0=0 at eq
    simpa only [tr,add_zero] using eq
  have headZero (x : Base) : a.1 (embed x) 0=0 := LinearMap.congr_fun vanish x
  let low := tail.comp (a.1.toLinearMap.comp layerLinear)
  have li : Function.Injective low := by
    intro x y eq
    apply embed.injective
    apply a.1.injective
    have h₁ := parts (a.1 (embed x))
    have h₂ := parts (a.1 (embed y))
    rw [headZero,zero_smul,zero_add] at h₁ h₂
    exact h₁.trans ((congrArg embed eq).trans h₂.symm)
  let g := LinearEquiv.ofBijective low ⟨li,Finite.surjective_of_injective li⟩
  refine ⟨(g,tail a.2),fun x => ?_⟩
  have h := parts (act a (embed x))
  have h₀ : act a (embed x) 0=0 := by change a.1 (embed x) 0 + a.2 0=0; rw [headZero,tr,zero_add]
  rw [h₀,zero_smul,zero_add] at h
  exact h.trans (congrArg embed (map_add tail _ _))

end Green51ElevenCone
#print axioms Green51ElevenCone.layer_motion
