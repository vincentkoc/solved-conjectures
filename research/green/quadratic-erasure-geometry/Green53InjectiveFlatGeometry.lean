import Green53ConeFlatWitnesses

/-! # Linear and affine flat dimensions inside an injective image -/

open scoped Pointwise

namespace Green53ErasedGeometry

local notation "F" => ZMod 2
variable {U V : Type*} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]
  [Finite U] [Finite V]

theorem image_rank (f : U →ₗ[F] V) (hf : Function.Injective f) (H : Submodule F U) :
    Module.finrank F (H.map f)=Module.finrank F H := by
  have h := LinearMap.finrank_range_of_inj (f:=f.comp H.subtype) (hf.comp Subtype.val_injective)
  have eq' : LinearMap.range (f.comp H.subtype)=H.map f := by
    ext v
    constructor
    · rintro ⟨z,rfl⟩
      exact ⟨z.val,z.property,rfl⟩
    · rintro ⟨z,hz,rfl⟩
      exact ⟨⟨z,hz⟩,rfl⟩
  rwa [eq'] at h

theorem pulled_linear (f : U →ₗ[F] V) (hf : Function.Injective f) (A : Set U)
    (H : Submodule F V) (inside : (H : Set V)⊆ f '' A) :
    ∃ K : Submodule F U, (K : Set U)⊆A ∧ Module.finrank F K=Module.finrank F H := by
  let K := H.comap f
  have eq' : K.map f=H := by
    ext v
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact hu
    · intro h
      obtain ⟨u,_,rfl⟩ := inside h
      exact ⟨u,h,rfl⟩
  refine ⟨K,?_,eq' ▸ (image_rank f hf K).symm⟩
  intro u hu
  obtain ⟨p,hp,he⟩ := inside hu
  exact hf he ▸ hp

theorem pulled_affine (f : U →ₗ[F] V) (hf : Function.Injective f) (A : Set U)
    (S : AffineSubspace F V) (hit : (S : Set V).Nonempty) (inside : (S : Set V)⊆ f '' A) :
    ∃ T : AffineSubspace F U, (T : Set U).Nonempty ∧ (T : Set U)⊆A ∧
      Module.finrank F T.direction=Module.finrank F S.direction := by
  let T := S.comap f.toAffineMap
  have eq' : T.map f.toAffineMap=S := by
    ext v
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact hu
    · intro h
      obtain ⟨u,_,rfl⟩ := inside h
      exact ⟨u,h,rfl⟩
  obtain ⟨v,hv⟩ := hit
  obtain ⟨u,_,rfl⟩ := inside hv
  refine ⟨T,⟨u,hv⟩,?_,?_⟩
  · intro x hx
    obtain ⟨w,hw,he⟩ := inside hx
    exact hf he ▸ hw
  · rw [←eq',AffineSubspace.map_direction]
    exact (image_rank f hf T.direction).symm

end Green53ErasedGeometry

#print axioms Green53ErasedGeometry.image_rank
#print axioms Green53ErasedGeometry.pulled_linear
#print axioms Green53ErasedGeometry.pulled_affine
