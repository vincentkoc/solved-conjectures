import Green53OneMissingValue

/-! # A quadratic selector adding one missing output bit while retaining all input directions -/

open scoped Pointwise

namespace Green53QuadraticProfiles

local notation "F" => ZMod 2
variable {U V : Type*} [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V]

def selector_polar (B : U →ₗ[F] U →ₗ[F] V) :
    (F × (V × U)) →ₗ[F] (F × (V × U)) →ₗ[F] (F × V) :=
  LinearMap.mk₂ F (fun a x => (0, B a.2.2 x.2.2 + a.1 • x.2.1 + x.1 • a.2.1))
    (by intro a b x;apply Prod.ext <;> simp [map_add,add_smul,smul_add] <;> abel)
    (by intro r a x;apply Prod.ext <;> simp [smul_smul,smul_add,mul_comm] <;> module)
    (by intro a x y;apply Prod.ext <;> simp [map_add,add_smul,smul_add] <;> abel)
    (by intro r a x;apply Prod.ext <;> simp [smul_smul,smul_add,mul_comm] <;> module)

theorem selector_quadratic (f : U → V) (B : U →ₗ[F] U →ₗ[F] V)
    (quad : ∀ a x, f x + f (x+a) = B a x + (f 0 + f a)) (a x : F × (V × U)) :
    selector_map f x + selector_map f (x+a) =
      selector_polar B a x + (selector_map f 0 + selector_map f a) := by
  apply Prod.ext
  · change x.1+(x.1+a.1)=0+(0+a.1)
    simp only [← add_assoc,ZModModule.add_self,zero_add]
  · change (f x.2.2 + x.1 • x.2.1) +
        (f (x.2.2 + a.2.2) + (x.1+a.1) • (x.2.1+a.2.1)) =
      (B a.2.2 x.2.2 + a.1 • x.2.1 + x.1 • a.2.1) +
        ((f 0 + (0:F) • (0:V)) + (f a.2.2 + a.1 • a.2.1))
    have h := quad a.2.2 x.2.2
    simp only [zero_smul,add_zero,add_smul,smul_add]
    have term := ZModModule.add_self (x.1 • x.2.1)
    linear_combination (norm := abel) h + term

def extend_example (E : OneMissing U V) : OneMissing (F × (V × U)) (F × V) where
  value := selector_map E.value
  polar := selector_polar E.polar
  quadratic := selector_quadratic E.value E.polar E.quadratic
  missing := (0,E.missing)
  image := selector_image E
  no_period := selector_periods E

end Green53QuadraticProfiles

#print axioms Green53QuadraticProfiles.selector_polar
#print axioms Green53QuadraticProfiles.selector_quadratic
#print axioms Green53QuadraticProfiles.extend_example
