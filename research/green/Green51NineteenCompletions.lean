import Green51TwentyLabelCount

/-! # Deletions of maximum twenty-point sets -/

open Finset Green50Downsets Green51TwentyOrbitClassification Green51TwentyCodeModels
open Green51TenDimensions Green51FrameExtension Green51TwentyLabelCount
open scoped Classical Pointwise
namespace Green51NineteenCompletions
local notation "V" => Cube 12

theorem extends_iff (A : Finset V) (size : A.card=19) :
    (∃ x∉A, Extremal (insert x A)) ↔
      ∃ k∈surviving, ∃ d∈labelSet k, SameOrbit A ((labelSet k).erase d) := by
  classical
  constructor
  · rintro ⟨x,hx,n,h⟩
    obtain ⟨k,⟨g,t,rel⟩,_⟩ := (Green51EffectiveTwenty.classification _ n).mp h
    let f : V → V := fun a => g a+t
    have inj : Function.Injective f := fun _ _ e => g.injective (add_right_cancel e)
    change (insert x A).image f=labelSet k.val at rel
    have outside : f x∉A.image f := by
      rintro mem
      obtain ⟨y,hy,eq⟩ := mem_image.mp mem
      exact hx (inj eq ▸ hy)
    rw [image_insert] at rel
    exact ⟨k.val,k.property,f x,rel ▸ mem_insert_self _ _,g,t,by rw [←rel,erase_insert outside]⟩
  · rintro ⟨k,hk,d,hd,g,t,rel⟩
    let x := g.symm (d-t)
    have fx : g x+t=d := by simp [x]
    have fresh : x∉A := by
      intro hx
      have mem := mem_image_of_mem (fun a => g a+t) hx
      rw [rel,fx] at mem
      exact (mem_erase.mp mem).1 rfl
    have equiv : SameOrbit (insert x A) (labelSet k) := ⟨g,t,by rw [image_insert,fx,rel,insert_erase hd]⟩
    exact ⟨x,fresh,by rw [card_insert_of_notMem fresh,size],preserves_avoidance (reverse_orbit equiv)
      ((avoids k).mpr hk)⟩

end Green51NineteenCompletions
#print axioms Green51NineteenCompletions.extends_iff