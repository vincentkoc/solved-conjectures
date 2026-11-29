import Green33EvenOrderFifthIdentity
import Green33SecondFourthCorrelation

/-! Labeled doubling counts repeated images with multiplicity. This
preserves the two-step mask identities when the group has two-torsion. -/
namespace Green33EvenOrderDefect
open Finset Green33FifthDeficit Green33SparseReflection Green33CrossDilation
open Green33Multiplicity Green33ReflectionRigidity
open scoped Classical
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {G:Type} [AddCommGroup G] [DecidableEq G]

noncomputable def weight (A:Finset G) (φ:G→G):Algebra5 G:=∑ a∈A,point (φ a)

private theorem coeff_point (a z:G):(point a).coeff z=if a=z then 1 else 0:=by
  simp only [point,AddMonoidAlgebra.coeff_single,Finsupp.single_apply]

theorem weight_coeff (A:Finset G) (φ:G→G) (z:G):
    (weight A φ).coeff z=((A.filter (fun a=>φ a=z)).card:ZMod 5):=by
  classical
  simp only [weight,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,coeff_point,card_filter,
    Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

omit [DecidableEq G] in
private theorem pt_mul (a b:G):point a*point b=point (a+b):=by simp [point,AddMonoidAlgebra.single_mul_single]

theorem product_weight_coeff (A B:Finset G) (φ:G→G) (z:G):
    (mask 5 A*weight B φ).coeff z=(((A×ˢB).filter (fun p:G×G=>p.1+φ p.2=z)).card:ZMod 5):=by
  change ((∑ a∈A,point a)*(∑ b∈B,point (φ b))).coeff z=_
  simp only [sum_mul,mul_sum,pt_mul,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,coeff_point,
    card_filter,sum_product,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

  rw [sum_comm]

omit [DecidableEq G] in
theorem move_weight (A:Finset G) (φ:G→G):doubleMove (weight A φ)=weight A (fun a=>twice (φ a)):=by
  simp only [weight,map_sum,move_point,twice]

theorem move_original (A:Finset G):doubleMove (mask 5 A)=weight A twice:=by
  change doubleMove (weight A id)=_
  exact move_weight A id

variable [Fintype G]
theorem full_weight (A:Finset G) (φ:G→G):mask 5 (univ:Finset G)*weight A φ=(A.card:Algebra5 G)*mask 5 univ:=by
  simp [weight,mul_sum,full_point,nsmul_eq_mul]

#print axioms weight_coeff
#print axioms product_weight_coeff
#print axioms move_weight
#print axioms full_weight
end Green33EvenOrderDefect
