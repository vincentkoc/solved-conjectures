import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Field.Equiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Recovering a field automorphism from two reciprocal additive maps. -/

namespace Erdos722.HoleGeometry
variable {K : Type*} [Field K]

private theorem hua_identity {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) (hab : b⁻¹ ≠ a) :
    a - (a⁻¹ + (b⁻¹ - a)⁻¹)⁻¹ = a^2 * b := by
  have frac (x y : K) (hx : x ≠ 0) (hy : y ≠ 0) :
      x⁻¹+y⁻¹ = (x+y)/(x*y) := by
    field_simp
    ring
  rw [frac a _ ha (sub_ne_zero.mpr hab), add_sub_cancel, inv_div, div_inv_eq_mul]
  field_simp
  ring

/-- Hua's identity forces the two reciprocal additive bijections to satisfy a
quadratic multiplication law. No assumption on the characteristic is needed. -/
theorem reciprocal_square_product (f g : K ≃+ K)
    (h : ∀ x : K, g x⁻¹ = (f x)⁻¹) (a b : K) :
    f (a^2*b) = (f a)^2*g b := by
  have h' (x : K) : f x⁻¹ = (g x)⁻¹ := by
    simpa only [inv_inv] using (congrArg Inv.inv (h x⁻¹)).symm
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  by_cases hab : b⁻¹ = a
  · subst a
    rw [sq, mul_assoc, inv_mul_cancel₀ hb, mul_one, h', sq, mul_assoc,
      inv_mul_cancel₀ ((map_ne_zero_iff g g.injective).mpr hb), mul_one]
  have fa : f a ≠ 0 := fun h0 ↦ ha (f.injective (h0.trans (map_zero f).symm))
  have gb : g b ≠ 0 := fun h0 ↦ hb (g.injective (h0.trans (map_zero g).symm))
  have hfg : (g b)⁻¹ ≠ f a := by
    rw [← h']
    exact fun e ↦ hab (f.injective e)
  rw [← hua_identity ha hb hab, map_sub, h', map_add, h, h, map_sub, h',
    hua_identity fa gb hfg]

/-- Over a quadratically perfect field, a normalized additive bijection
whose reciprocal conjugate is additive is a field automorphism. -/
def fieldEquivOfReciprocal (f g : K ≃+ K) (h : ∀ x : K, g x⁻¹ = (f x)⁻¹)
    (h1 : f 1 = 1) (hsq : ∀ x : K, ∃ y, y^2 = x) : RingEquiv K K where
  toEquiv := f.toEquiv
  map_add' := f.map_add
  map_mul' a b := by
    obtain ⟨u, rfl⟩ := hsq a
    have fg (x : K) : f x = g x := by simpa [h1] using reciprocal_square_product f g h 1 x
    have sq' : f (u^2) = (f u)^2 := by
      simpa [← fg, h1] using reciprocal_square_product f g h u 1
    change f (u^2*b) = f (u^2)*f b
    rw [reciprocal_square_product f g h, sq', fg b]

#print axioms reciprocal_square_product
#print axioms fieldEquivOfReciprocal
end Erdos722.HoleGeometry
