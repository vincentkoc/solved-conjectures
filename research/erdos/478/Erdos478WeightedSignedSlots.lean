import Erdos478SignClosedProducts

/-! # Joint capacities for mixed products and their negatives -/
namespace Erdos478.SignedProducts

open Finset

def signCapacity : Kind → Kind → ℕ
  | .empty,_ | _,.empty | .even,.even | .odd,.odd => 0
  | _,_ => 8

theorem saturated_codes : ∀ s t : Shape,
    (codes (saturate s) (saturate t)).card ≤ signCapacity (kind s) (kind t) := by decide +kernel

variable {A : Type*} [Fintype A]

private theorem by_population (k : A → Kind) (f : Kind → ℕ) :
    ∑ a : A, f (k a) = ∑ i : Kind, population k i * f i := by
  classical
  rw [←sum_fiberwise_of_maps_to (s:=univ) (t:=univ) (g:=k) (fun _ _ => mem_univ _) (fun a => f (k a))]
  apply sum_congr rfl
  intro i _
  calc
    _ = ∑ a ∈ univ.filter (fun a => k a=i), f i :=
      sum_congr rfl (fun _ h => congrArg f (mem_filter.mp h).2)
    _ = _ := by simp [population]

private theorem five (f : Kind → ℕ) :
    ∑ i : Kind, f i=f .empty+f .even+f .odd+f .mixed+f .full := by
  rw [show (univ : Finset Kind)={.empty,.even,.odd,.mixed,.full} by decide]
  simp [add_assoc]

theorem sign_pair_capacity (k : A → Kind) :
    let e := population k .even
    let o := population k .odd
    let m := population k .mixed
    let f := population k .full
    ∑ x : A,∑ y : A,signCapacity (k x) (k y)=16*e*o+16*(m+f)*(e+o)+8*(m+f)^2 := by
  dsimp only
  calc
    _ = ∑ i : Kind, population k i * ∑ j : Kind, population k j * signCapacity i j := by simp_rw [←by_population]
    _ = _ := by simp_rw [five]; simp only [signCapacity]; ring

/-- The two discrepancies are the exact slack in the quadratic capacity estimate. -/
theorem joint_identity (e o m f : ℤ) :
    12*(2*e+2*o+3*m+4*f)^2-5*(2*(8*e*o+8*m*(e+o)+16*f*(e+o)+6*m^2+16*m*f+8*f^2)+
      (16*e*o+16*(m+f)*(e+o)+8*(m+f)^2))=8*(e+o-m-3*f)^2+40*(e-o)^2 := by ring

#print axioms saturated_codes
#print axioms sign_pair_capacity
#print axioms joint_identity
end Erdos478.SignedProducts
