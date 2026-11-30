import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Finite additive puncture coordinates interchanged by inversion.
The field argument follows Hua's identity, as in Mattarei's treatment of
inverse-closed additive groups. -/

namespace Erdos722.TwoPunctures
variable {K : Type*} [Field K]

/-- An additive pair exchanged by inversion is closed under the mixed
quadratic products with the first factor in the first group. -/
theorem mixed_products (A B : AddSubgroup K) (ab : ∀ x∈A,x⁻¹∈B) (ba : ∀ y∈B,y⁻¹∈A)
    {x y : K} (hx : x∈A) (hy : y∈B) : x^2*y∈A := by
  by_cases x0 : x=0
  · simp [x0]
  by_cases y0 : y=0
  · simp [y0]
  by_cases eq : y⁻¹=x
  · rw [←eq,sq,mul_assoc,inv_mul_cancel₀ y0,mul_one]
    exact ba y hy
  let c := y⁻¹-x
  have cn : c ≠ 0 := sub_ne_zero.mpr eq
  have hc : c∈A := A.sub_mem (ba y hy) hx
  have hs : x⁻¹+c⁻¹∈B := B.add_mem (ab x hx) (ab c hc)
  have hi : x-(x⁻¹+c⁻¹)⁻¹∈A := A.sub_mem hx (ba _ hs)
  have frac (u v : K) (hu : u≠0) (hv : v≠0) : u⁻¹+v⁻¹=(u+v)/(u*v) := by
    field_simp
    ring
  have ec : x+c=y⁻¹ := add_sub_cancel _ _
  rw [frac x c x0 cn,ec,inv_div,div_inv_eq_mul] at hi
  have prod : x-(x*c)*y=x^2*y := by
    dsimp [c]
    field_simp
    ring
  exact prod ▸ hi

/-- With one in the first group, both groups coincide. In a binary field,
finiteness makes squaring onto this group and the common group is a subfield. -/
theorem finite_inverse_subfield [CharP K 2] (A B : AddSubgroup K) [Finite A]
    (oneA : (1:K)∈A) (ab : ∀ x∈A,x⁻¹∈B) (ba : ∀ y∈B,y⁻¹∈A) :
    ∃ S : Subfield K, S.toAddSubgroup=A ∧ S.toAddSubgroup=B := by
  have oneB : (1:K)∈B := by simpa only [inv_one] using ab 1 oneA
  have back : B≤A := fun y hy ↦ by simpa only [one_pow,one_mul] using mixed_products A B ab ba oneA hy
  have forth : A≤B := fun x hx ↦ by simpa only [one_pow,one_mul] using mixed_products B A ba ab oneB hx
  have sqA (x : A) : x.val^2∈A := by simpa only [mul_one] using mixed_products A B ab ba x.prop oneB
  let square (x : A) : A := ⟨x.val^2,sqA x⟩
  have onto : Function.Surjective square := Finite.surjective_of_injective (f:=square) (by
    intro x y he
    apply Subtype.ext
    simpa only [sq_eq_sq_iff_eq_or_eq_neg,CharTwo.neg_eq,or_self] using
      (show x.val^2=y.val^2 from congrArg Subtype.val he))
  let S : Subfield K := {
    A with
    one_mem' := oneA
    mul_mem' := by
      intro x y hx hy
      obtain ⟨z,hz⟩ := onto ⟨x,hx⟩
      have he : z.val^2=x := congrArg Subtype.val hz
      rw [←he]
      exact mixed_products A B ab ba z.prop (forth hy)
    inv_mem' := fun x hx ↦ back (ab x hx) }
  exact ⟨S,rfl,le_antisymm forth back⟩

#print axioms mixed_products
#print axioms finite_inverse_subfield
end Erdos722.TwoPunctures
