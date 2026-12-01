import Erdos722ReciprocalFiniteSubspaces
import Mathlib.Algebra.CharP.Basic

/-! A reciprocal pair containing one determines a subfield in odd
characteristic, even without finiteness. This is the unital case of the
inverse-closed subgroup argument of Hua and Mattarei. -/
namespace Erdos722.SublineEmbeddings
open TwoPunctures
variable {K : Type*} [Field K]

theorem odd_reciprocal_subfield (two : (2:K)≠0) (A B : AddSubgroup K)
    (oneA : (1:K)∈A) (ab : ∀ x∈A,x⁻¹∈B) (ba : ∀ y∈B,y⁻¹∈A) :
    ∃ S : Subfield K,S.toAddSubgroup=A ∧ S.toAddSubgroup=B := by
  have oneB : (1:K)∈B := by simpa only [inv_one] using ab 1 oneA
  have back : B≤A := fun y hy ↦ by simpa only [one_pow,one_mul] using mixed_products A B ab ba oneA hy
  have forth : A≤B := fun x hx ↦ by simpa only [one_pow,one_mul] using mixed_products B A ba ab oneB hx
  have halfB : (2:K)⁻¹∈B := ab 2 (by simpa only [one_add_one_eq_two] using A.add_mem oneA oneA)
  have sqhalf {x : K} (hx : x∈A) : x^2*(2:K)⁻¹∈A := mixed_products A B ab ba hx halfB
  let S : Subfield K := {
    A with
    one_mem' := oneA
    mul_mem' := by
      intro x y hx hy
      have hm := A.sub_mem (A.sub_mem (sqhalf (A.add_mem hx hy)) (sqhalf hx)) (sqhalf hy)
      have eq : (x+y)^2*(2:K)⁻¹-x^2*(2:K)⁻¹-y^2*(2:K)⁻¹=x*y := by
        field_simp
        ring
      exact eq ▸ hm
    inv_mem' := fun x hx ↦ back (ab x hx) }
  exact ⟨S,rfl,le_antisymm forth back⟩

theorem reciprocal_subfield (A B : AddSubgroup K) [Finite A]
    (oneA : (1:K)∈A) (ab : ∀ x∈A,x⁻¹∈B) (ba : ∀ y∈B,y⁻¹∈A) :
    ∃ S : Subfield K,S.toAddSubgroup=A ∧ S.toAddSubgroup=B := by
  by_cases two : (2:K)=0
  · let : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by simpa using two)
    exact finite_inverse_subfield A B oneA ab ba
  · exact odd_reciprocal_subfield two A B oneA ab ba

#print axioms odd_reciprocal_subfield
#print axioms reciprocal_subfield
end Erdos722.SublineEmbeddings
