import Green53LiftedErasureShape
import Green53TaggedSelectorDerivatives

/-! # Extend a tagged erasure model by one output bit -/

open scoped Pointwise

open Green53QuadraticProfiles Green53ColourProducts
namespace Green53ErasedGeometry

local notation "F" => ZMod 2
variable {I V U W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup U] [Module F U]
  [AddCommGroup W] [Module F W]

noncomputable def extend_erasure (E : ErasureModel I V U W) :
    ErasureModel (Option I) V (F × (W × U)) (F × W) where
  toBalancedModel := extend_balanced E.toBalancedModel
  kept := lift_kept E.kept
  missing := (lift_missing E.kept).trans E.missing
  encode := lifted_parameters E
  unique := lifted_code E
  tag := (LinearMap.inr F F W).comp E.tag
  faithful := fun _ _ h => E.faithful (congrArg Prod.snd h)
  shape := lift_shape E
  derivative := lift_derivative E

end Green53ErasedGeometry

#print axioms Green53ErasedGeometry.extend_erasure
