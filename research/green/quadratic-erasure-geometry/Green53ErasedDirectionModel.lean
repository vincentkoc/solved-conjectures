import Green53BinaryColumnCone
import Green53CompleteColourTests
import Green53UniformCommonDifferenceModels

/-! # A linear parametrization of the common differences after erasing one type -/

open scoped Pointwise

open Green53QuadraticProfiles Green53ColourProducts
namespace Green53ErasedGeometry

local notation "F" => ZMod 2
variable {I V U W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup U] [Module F U]
  [AddCommGroup W] [Module F W]

def derivative_values (f : U → W) (z : U) := Set.range (fun x => f x + f (x+z))

structure ErasureModel (I V U W : Type*) [AddCommGroup V] [Module F V] [AddCommGroup U] [Module F U]
    [AddCommGroup W] [Module F W] extends BalancedModel U W where
  kept : Set W
  missing : {y : W // y∉kept} ≃ V
  encode : (V × (I → V)) →ₗ[F] U
  unique : Function.Injective encode
  tag : V →ₗ[F] W
  faithful : Function.Injective tag
  shape : selected_doubles value kept = encode '' column_cone I V
  derivative : ∀ p∈column_cone I V, derivative_values value (encode p)={0,tag p.1}

def lifted_parameters (E : ErasureModel I V U W) :
    (V × (Option I → V)) →ₗ[F] (F × (W × U)) where
  toFun p := (0,E.tag (p.2 none),E.encode (p.1,fun i => p.2 (some i)))
  map_add' x y := by
    change ((0:F),E.tag (x.2 none+y.2 none),_) = _
    rw [map_add]
    refine Prod.ext (by simp) ?_
    refine Prod.ext rfl ?_
    exact E.encode.map_add (x.1,fun i => x.2 (some i)) (y.1,fun i => y.2 (some i))
  map_smul' a x := by
    apply Prod.ext (by simp)
    apply Prod.ext (E.tag.map_smul _ _)
    exact E.encode.map_smul a (x.1,fun i => x.2 (some i))

theorem lifted_code (E : ErasureModel I V U W) : Function.Injective (lifted_parameters E) := by
  rintro ⟨v,p⟩ ⟨w,q⟩ eq'
  have h := E.unique (congrArg (fun z : F × (W × U) => z.2.2) eq')
  change (v,fun i => p (some i))=(w,fun i => q (some i)) at h
  have vw : v=w := congrArg Prod.fst h
  refine Prod.ext vw ?_
  funext i
  cases i with
  | none => exact E.faithful (congrArg (fun z : F × (W × U) => z.2.1) eq')
  | some i => exact congrFun (congrArg Prod.snd h) i

end Green53ErasedGeometry

#print axioms Green53ErasedGeometry.derivative_values
#print axioms Green53ErasedGeometry.ErasureModel
#print axioms Green53ErasedGeometry.lifted_parameters
#print axioms Green53ErasedGeometry.lifted_code
