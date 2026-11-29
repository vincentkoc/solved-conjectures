import Green51ElevenCone
import Green51AffineCodeOrbits

/-! # Descending affine equivalences to a hyperplane -/

open Finset Green50Downsets Green51SimplexSection Green51AffineCodeOrbits
open Green51TwentyOrbitClassification
namespace Green51ElevenCone
local notation "F" => ZMod 2

def layerLinear : Base →ₗ[F] Ambient where
  toFun := zeroLayer
  map_add' x y := by funext i; exact Fin.cases (by rfl) (fun _ => rfl) i
  map_smul' c x := by funext i; exact Fin.cases (by simp [zeroLayer]) (fun _ => rfl) i

theorem embedded_kernel {n : ℕ} (a : Fin n → Base) :
    (augmented (fun i => embed (a i))).ker=(augmented a).ker := by
  let f : F × Base →ₗ[F] F × Ambient := (LinearMap.fst F F Base).prod
    (layerLinear.comp (LinearMap.snd F F Base))
  have inj : Function.Injective f := by
    intro x y h
    have h₁ : x.1=y.1 := congrArg (fun p : F × Ambient => p.1) h
    have h₂ : embed x.2=embed y.2 := congrArg (fun p : F × Ambient => p.2) h
    exact Prod.ext h₁ (embed.injective h₂)
  ext v
  change augmented (fun i => embed (a i)) v=0 ↔ augmented a v=0
  have eq : f (augmented a v)=augmented (fun i => embed (a i)) v := by
    simp only [augmented,Fintype.linearCombination_apply,map_sum,map_smul]
    rfl
  rw [←eq,←map_zero f,inj.eq_iff]

theorem descend {A B : Finset Base} (asize : A.card=18) (bsize : B.card=18)
    (h : SameOrbit (A.map embed) (B.map embed)) :
    ∃ (g : Base ≃ₗ[F] Base) (t : Base),A.image (fun x => g x+t)=B := by
  classical
  let label (S : Finset Base) (size : S.card=18) : ↥S ≃ Fin 18 :=
    S.equivFin.trans (finCongr size)
  let sites (S : Finset Base) (size : S.card=18) (i : Fin 18) : Base := ((label S size).symm i).val
  have inj (S : Finset Base) (size : S.card=18) : Function.Injective (sites S size) :=
    Subtype.val_injective.comp (label S size).symm.injective
  have image (S : Finset Base) (size : S.card=18) : univ.image (sites S size)=S := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      exact ((label S size).symm j).property
    · intro hx
      refine mem_image.mpr ⟨label S size ⟨x,hx⟩,mem_univ _,?_⟩
      simp [sites]
  have liftImage (S : Finset Base) (size : S.card=18) :
      univ.image (fun i => embed (sites S size i))=S.map embed := by
    calc
      _ = (univ.image (sites S size)).image embed := (Finset.image_image ..).symm
      _ = S.image embed := congrArg (fun U : Finset Base => U.image embed) (image S size)
      _ = _ := (map_eq_image ..).symm
  have rel := (orbit_iff (0:Fin 18) _ _ (embed.injective.comp (inj A asize))).mp
    (show SameOrbit (univ.image (fun i => embed (sites A asize i)))
      (univ.image (fun i => embed (sites B bsize i))) from by rwa [liftImage,liftImage])
  change Equivalent (augmented (fun i => embed (sites A asize i))).ker
    (augmented (fun i => embed (sites B bsize i))).ker at rel
  rw [embedded_kernel,embedded_kernel] at rel
  have hd := (orbit_iff (0:Fin 18) _ _ (inj A asize)).mpr rel
  rwa [image A asize,image B bsize] at hd

end Green51ElevenCone
#print axioms Green51ElevenCone.descend
