import Green33MooreFifthMask

/-! The fifth-power residue, including the exact correction at each
quintuple image and at every original label. -/
namespace Green33TopOrders
open Finset Green33EvenOrderDefect Green33FifthDeficit Green33Multiplicity Green33DilatedProfile
open Green33SparseReflection Green33CrossDilation Green33ReflectionRigidity
open scoped Classical
variable {G:Type} [AddCommGroup G] [Fintype G] [DecidableEq G]
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem exact_coefficient (D:Finset G) (e:ℕ) (bij:Function.Bijective (twice:G→G))
    (profile:∀ z:G,reps D z+diagonalReps D z=if z=0 then D.card+e else 2) (z:G) :
    let k:ZMod 5:=D.card
    let L:=k+e-2
    let q:ZMod 5:=Fintype.card G
    (slopeCount D fourfold z:ZMod 5)=(4*q+4*L-4*k+2)*k-2*L*dilated D z+
      (L^2+L)*(if z∈D then 1 else 0)-((D.filter (fun x=>5 • x=z)).card:ZMod 5) := by
  let X:=mask 5 D
  let N:=weight D twice
  let P:=weight D fourfold
  let J:=mask 5 (univ:Finset G)
  let k:ZMod 5:=D.card
  let L:=k+e-2
  let q:ZMod 5:=Fintype.card G
  let φ:=algebraMap (ZMod 5) (Algebra5 G)
  let _ : CharP (Algebra5 G) 5:=charP_of_injective_algebraMap (algebraMap (ZMod 5) (Algebra5 G)).injective 5
  have five:(X^5).coeff z=((D.filter (fun x=>5 • x=z)).card:ZMod 5):=by
    dsimp only [X,mask];rw [sum_pow_char 5]
    simp only [AddMonoidAlgebra.single_pow,one_pow,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,
      AddMonoidAlgebra.coeff_single,Finsupp.single_apply,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
  have law:X*P=φ ((4*q+4*L-4*k+2)*k)*J-φ (2*L)*(X*N)+φ (L^2+L)*X-X^5:=by
    simpa only [φ,k,q,L,map_mul,map_add,map_pow,map_sub,map_natCast,map_ofNat] using exact_mask D e bij profile
  have coeff:=congrArg (fun M:Algebra5 G=>M.coeff z) law
  change ((mask 5 D)^5).coeff z=_ at five
  dsimp only [φ,X,P,N,J] at coeff
  have dc:(mask 5 D*weight D twice).coeff z=(dilated D z:ZMod 5):=by
    simpa only [←double_count,slopeCount] using product_weight_coeff D D twice z
  have gc:(mask 5 D*weight D fourfold).coeff z=(slopeCount D fourfold z:ZMod 5):=product_weight_coeff _ _ _ _
  simpa only [AddMonoidAlgebra.coeff_add,AddMonoidAlgebra.coeff_sub,Finsupp.add_apply,Finsupp.sub_apply,
    scalar_coeff,dc,gc,mask_coeff,mem_univ,if_true,five,mul_one] using coeff

#print axioms exact_coefficient
end Green33TopOrders
