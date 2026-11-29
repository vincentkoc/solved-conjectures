import Green33BinaryUniformCoefficient
import Green33BoundedDilationFibers

/-! Outside two basis translates and the quintuple image, the fifth
identity predicts the fourth-dilation count from the binary population
and two values of the second-dilation count. -/
namespace Green33EvenOrderDefect
open Finset Green33FifthDeficit Green33CrossDilation Green33SparseReflection Green33TorsionDeficit
open Green33Multiplicity Green33DilatedProfile Green33ReflectionRigidity
open scoped Classical
variable {G:Type} [AddCommGroup G] [DecidableEq G] [Fintype G]
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def residue5 (k u E d T a b:ℕ):ZMod 5:=
  2*(k:ZMod 5)*(k^2+2)+2*((T:ZMod 5)*d-k)-2*(k+u-2)*a-2*E*b

theorem residue_outside (D:Finset G) (s z:G) (u E:ℕ) (extra:u+E=3) (tors:s+s=0)
    (size:D.card^2=2*Fintype.card G+1)
    (prof:∀ w,reps D w+diagonalReps D w=(if w=0 then D.card+u else 2)+(if w=s then E else 0))
    (d0:z∉D) (ds:z-s∉D) (out:z∉D.image (fun x=>5 • x)):
    (slopeCount D fourfold z:ZMod 5)=residue5 D.card u E (cell D (projection G) (projection G z)).card
      (twoTorsion G).card (dilated D z) (dilated D (z-s)) := by
  let X:=mask 5 D
  let N:=weight D twice
  let P:=weight D fourfold
  let J:=mask 5 (univ:Finset G)
  let V:=weight (univ:Finset G) twice
  let k:ZMod 5:=D.card
  let q:ZMod 5:=Fintype.card G
  let L:ZMod 5:=k+u-2
  let φ:=algebraMap (ZMod 5) (Algebra5 G)
  let _ : CharP (Algebra5 G) 5:=charP_of_injective_algebraMap (algebraMap (ZMod 5) (Algebra5 G)).injective 5
  have five:(X^5).coeff z=0:=by
    dsimp only [X,mask];rw [sum_pow_char 5]
    simp only [AddMonoidAlgebra.single_pow,one_pow,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,
      AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
    apply sum_eq_zero;intro a ha;apply if_neg
    exact fun he=>out (mem_image.mpr ⟨a,ha,he⟩)
  have law:X*P=φ ((4*q+4)*k)*J+φ 2*(X*V)-φ (2*L)*(X*N)-φ (2*E)*((X*N)*point s)+
      φ (L^2+E^2+L+E)*X+φ (2*L*E)*(X*point s)-X^5:=by
    simpa only [φ,k,q,L,map_mul,map_add,map_pow,map_sub,map_natCast,map_ofNat] using one_fifth_mask D s u E extra tors prof
  have coeff:=congrArg (fun M:Algebra5 G=>M.coeff z) law
  change ((mask 5 D)^5).coeff z=0 at five
  dsimp only [φ,X,P,N,V,J] at coeff
  have dcoeff (w:G):(mask 5 D*weight D twice).coeff w=(dilated D w:ZMod 5):=by
    simpa only [←double_count,slopeCount] using product_weight_coeff D D twice w
  have fourthcoeff:(mask 5 D*weight D fourfold).coeff z=(slopeCount D fourfold z:ZMod 5):=product_weight_coeff _ _ _ _
  simp only [AddMonoidAlgebra.coeff_add,AddMonoidAlgebra.coeff_sub,Finsupp.add_apply,Finsupp.sub_apply,
    scalar_coeff,shift_coeff,uniform_coefficient,dcoeff,fourthcoeff,mask_coeff,mem_univ,if_true,if_neg d0,
    if_neg ds,five,mul_zero,mul_one,add_zero,sub_zero] at coeff
  have vol:k^2=2*q+1:=by
    simpa only [k,q,Nat.cast_pow,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using congrArg (fun n:ℕ=>(n:ZMod 5)) size
  change (slopeCount D fourfold z:ZMod 5)=_ at coeff
  rw [coeff];dsimp only [residue5,L,k,q];push_cast
  dsimp only [k,q] at vol
  linear_combination -2*(D.card:ZMod 5)*vol

theorem exceptional_sites (D:Finset G) (s:G):
    ∃ U:Finset G,U.card≤3*D.card ∧ ∀ z∉U,z∉D ∧ z-s∉D ∧ z∉D.image (fun x=>5 • x):=by
  let A:=D.image (fun x=>x+s)
  let B:=D.image (fun x=>5 • x)
  refine ⟨D∪A∪B,?_,?_⟩
  · have a:A.card≤D.card:=card_image_le
    have b:B.card≤D.card:=card_image_le
    have h:=card_union_le D A
    have j:=card_union_le (D∪A) B
    omega
  · intro z hz
    simp only [mem_union,not_or] at hz
    exact ⟨hz.1.1,fun h=>hz.1.2 (mem_image.mpr ⟨_,h,sub_add_cancel ..⟩),hz.2⟩

#print axioms residue_outside
#print axioms exceptional_sites
end Green33EvenOrderDefect
