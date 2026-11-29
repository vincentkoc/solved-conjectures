import Green33EllipseDirectionPencil
import Green33AffineSecantDirections

/-! The ellipse equation and its secants in affine coordinates. -/

open Finset QuadraticAlgebra Green33AffineSecants
open scoped Classical

namespace Green33NormOne

variable {F : Type*} [Field F] (D : F) [Fact (∀ r : F, r^2≠D+0*r)]

def asVector (a : F × F) : Plane D := ⟨a.1,a.2⟩

def coordinates (u : unitary (Plane D)) : F × F := ((u:Plane D).re,(u:Plane D).im)

theorem coordinates_injective : Function.Injective (coordinates D) := by
  intro x y eq
  exact Subtype.ext (QuadraticAlgebra.ext (congrArg Prod.fst eq) (congrArg Prod.snd eq))

/-- These are precisely the ordinary affine points of the norm-one ellipse. -/
theorem on_ellipse (a : F × F) :
    (∃ u : unitary (Plane D), coordinates D u=a) ↔ a.1^2-D*a.2^2=1 := by
  constructor
  · rintro ⟨u,rfl⟩
    have h := congrArg QuadraticAlgebra.re (Unitary.coe_mul_star_self u)
    change ((u:Plane D)*star (u:Plane D)).re=1 at h
    simp only [re_mul,re_star,im_star,zero_mul,add_zero] at h
    change (u:Plane D).re^2-D*(u:Plane D).im^2=1
    linear_combination h
  · intro h
    have eq : asVector D a * star (asVector D a)=1 := by
      apply QuadraticAlgebra.ext <;> simp [asVector]
      · linear_combination h
      · ring
    exact ⟨⟨_,(Unitary.mem_iff).mpr ⟨(mul_comm ..).trans eq,eq⟩⟩,rfl⟩

/-- The label of the ordinary affine slope agrees with the field-direction label. -/
theorem slope_label (odd : (2:F)≠0) {a b : F × F} (ne : a≠b) :
    (pencil D (slope a b) : Plane D)=directionLabel (asVector D a-asVector D b) := by
  classical
  have nz : asVector D a-asVector D b≠0 := sub_ne_zero.mpr (fun e =>
    ne (Prod.ext (congrArg QuadraticAlgebra.re e) (congrArg QuadraticAlgebra.im e)))
  have nv : vector D (slope a b)≠0 := by cases slope a b <;> simp [vector,QuadraticAlgebra.ext_iff]
  apply (label_eq_iff D odd nv nz).mpr
  by_cases h : a.1=b.1
  · simp [Green33AffineSecants.slope,h,vector,asVector]
  · simp [Green33AffineSecants.slope,h,vector,asVector,sub_ne_zero.mpr h]

theorem slope_product (odd : (2:F)≠0) (x y : unitary (Plane D)) (ne : x≠y) :
    pencil D (slope (coordinates D x) (coordinates D y))=x*y := by
  apply Subtype.ext
  exact (slope_label D odd (fun e => ne (coordinates_injective D e))).trans (chord_product x y ne)

end Green33NormOne

#print axioms Green33NormOne.coordinates_injective
#print axioms Green33NormOne.on_ellipse
#print axioms Green33NormOne.slope_label
#print axioms Green33NormOne.slope_product
