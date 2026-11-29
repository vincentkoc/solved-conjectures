import Green53ErasureParameterChange

/-! # Transport an erasure model between finite coordinate spaces -/

open scoped Pointwise

open Green53QuadraticProfiles Green53ColourProducts
namespace Green53ErasedGeometry

local notation "F" => ZMod 2
variable {I J V W W' U U' : Type*} [AddCommGroup V] [Module F V] [AddCommGroup U] [Module F U]
  [AddCommGroup U'] [Module F U'] [AddCommGroup W] [Module F W] [AddCommGroup W'] [Module F W']

noncomputable def reindex_model (E : ErasureModel I V U W) (e : U ≃ₗ[F] U')
    (j : W ≃ₗ[F] W') (t : I ≃ J) : ErasureModel J V U' W' where
  toBalancedModel := transport_balanced E.toBalancedModel e j
  kept := j.symm ⁻¹' E.kept
  missing := (j.symm.toEquiv.subtypeEquiv (fun _ => Iff.rfl)).trans E.missing
  encode := e.toLinearMap.comp (E.encode.comp (reparam t).toLinearMap)
  unique := e.injective.comp (E.unique.comp (reparam t).injective)
  tag := j.toLinearMap.comp E.tag
  faithful := j.injective.comp E.faithful
  shape := by
    ext z
    change z∈selected_doubles (fun x => j (E.value (e.symm x))) _ ↔ _
    rw [transport_doubles,E.shape]
    constructor
    · rintro ⟨p,hp,hz⟩
      let L := reparam (V:=V) t
      refine ⟨L.symm p,(reparam_cone t _).mp (by simpa [L] using hp),?_⟩
      change e (E.encode (L (L.symm p)))=z
      simp [hz]
    · rintro ⟨p,hp,hz⟩
      exact ⟨_,(reparam_cone t p).mpr hp,by simpa using congrArg e.symm hz⟩
  derivative := by
    intro p hp
    change derivative_values (fun x => j (E.value (e.symm x))) (e (E.encode (reparam t p)))=_
    rw [transport_derivative,E.derivative _ ((reparam_cone t p).mpr hp)]
    simp [reparam,Set.image_insert_eq,Set.image_singleton]

end Green53ErasedGeometry

#print axioms Green53ErasedGeometry.reindex_model
