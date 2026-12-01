import Erdos722ReciprocalAdditiveMaps
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.LinearCombination

/-! The reciprocal-additive criterion over every finite field. In odd
characteristic polarize the square, and in characteristic two use finiteness
to invert squaring. The quadratic identity is Hua's. -/
namespace Erdos722.SublinePencils
open HoleGeometry
variable {K : Type*} [Field K] [Finite K]

theorem finite_reciprocal_mul (f g : K ≃+ K) (h : ∀ x : K,g x⁻¹=(f x)⁻¹)
    (h1 : f 1=1) (a b : K) : f (a*b)=f a*f b := by
  by_cases two : (2:K)=0
  · have inj : Function.Injective (fun x : K ↦ x^2) := by
      intro x y hxy
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hxy with he|he
      · exact he
      · calc
          x = -y := he
          _ = y := by linear_combination -y * two
    let e := fieldEquivOfReciprocal f g h h1 (Finite.injective_iff_surjective.mp inj)
    exact e.map_mul a b
  · have fg (x : K) : f x=g x := by simpa [h1] using reciprocal_square_product f g h 1 x
    have sq' (x : K) : f (x^2)=(f x)^2 := by
      simpa [←fg,h1] using reciprocal_square_product f g h x 1
    have eq := sq' (a+b)
    rw [show (a+b)^2=a^2+a*b+a*b+b^2 by ring] at eq
    simp only [map_add,sq'] at eq
    apply mul_left_cancel₀ two
    linear_combination eq

def finiteReciprocalEquiv (f g : K ≃+ K) (h : ∀ x : K,g x⁻¹=(f x)⁻¹)
    (h1 : f 1=1) : K ≃+* K where
  toEquiv := f.toEquiv
  map_add' := f.map_add
  map_mul' := finite_reciprocal_mul f g h h1

#print axioms finite_reciprocal_mul
#print axioms finiteReciprocalEquiv
end Erdos722.SublinePencils
