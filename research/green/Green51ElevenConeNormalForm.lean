import Green51ElevenCone
import Green51ApexMarker
import Green51IsolatedColumn

/-! # Normal form of a cone with a distinguished apex -/

open Finset Green50Downsets Green51TenDimensions Green51ApexMarker
open Green51CompletionModels Green51NineteenRelations Green51NineteenSpectrum
namespace Green51ElevenCone
local notation "F" => ZMod 2

theorem mark_apex (B : Finset Base) : Marked (cone B) apex := by
  refine ⟨mem_insert_self ..,(LinearMap.proj 0).comp (LinearMap.snd F F Ambient),?_⟩
  intro y hy
  rcases mem_insert.mp hy with h|h
  · subst y
    simp [apex]
  · obtain ⟨b,hb,rfl⟩ := mem_map.mp h
    have ne : embed b≠apex := fun e => (fresh B) (e ▸ mem_map_of_mem _ hb)
    rw [if_neg ne]
    rfl

theorem row_of_mark (k : ↥accepted) {x : Ambient} (h : Marked (model k.val) x) :
    k.val=5 ∧ x=site k.val 12 := by
  obtain ⟨hx,L,law⟩ := h
  rw [←site_image] at hx
  obtain ⟨i,_,rfl⟩ := mem_image.mp hx
  have all (j : Fin 19) := law (site k.val j) (site_image k.val ▸ mem_image_of_mem _ (mem_univ j))
  obtain ⟨hk,hi⟩ := unique_row_of_isolated k i L (by
    intro j
    simpa only [(site_injective k.val).eq_iff] using all j)
  exact ⟨hk,congrArg (site k.val) hi⟩

theorem normalized {B : Finset Base} (size : B.card=18) (avoid : ¬∃ p,FlatAt B p) :
    ∃ (g : Ambient ≃ₗ[F] Ambient) (t : Ambient),
      (cone B).image (fun x => g x+t)=model 5 ∧ g apex+t=site 5 12 := by
  obtain ⟨k,⟨g,t,eq⟩,_⟩ := (classification (cone B) (by rw [card,size])).mp
    (cone_avoids B (by omega) avoid)
  have h := push (mark_apex B) g t
  rw [eq] at h
  obtain ⟨hk,ha⟩ := row_of_mark k h
  exact ⟨g,t,hk ▸ eq,hk ▸ ha⟩

end Green51ElevenCone
#print axioms Green51ElevenCone.normalized
