import Green33ParitySurplusMask

/-! Outside five translates of the basis and its quintuple image,
only the three displayed second-dilation counts contribute. -/
namespace Green33CrossDilation
open Finset Green33SparseReflection Green33BipartiteEnergy Green33DilatedProfile Green33FifthDeficit
open Green33Multiplicity Green33ReflectionRigidity
open scoped Classical
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {G:Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

def prediction (k e left mid right:ℕ):ℕ:=
  2*k*(k^2+e+3)+(4+3*(k+e))*mid+left+right

private theorem residue_off (D:Finset G) (s z:G) (e:ℕ) (bij:Function.Bijective (fun x:G=>x+x))
    (size:D.card^2=2*Fintype.card G+2+e)
    (prof:∀ z,reps D z+diagonalReps D z=
      (if z=0 then D.card+e else 2)+(if z=s then 2 else 0)+(if z=-s then 2 else 0))
    (d0:z∉D) (d1:z-s∉D) (dm:z-(-s)∉D) (d2:z-(s+s)∉D) (dm2:z-(-s+-s)∉D)
    (out:z∉D.image (fun x=>5 • x)) :
    mixed D (doubled (doubled D)) z%5=prediction D.card e
      (dilated D (z-s)) (dilated D z) (dilated D (z+s))%5 := by
  let X:=mask 5 D
  let N:=mask 5 (doubled D)
  let J:=mask 5 (univ:Finset G)
  let P:=mask 5 (doubled (doubled D))
  let k:ZMod 5:=D.card
  let L:ZMod 5:=k+e-2
  let φ:=algebraMap (ZMod 5) (Algebra5 G)
  let _ : CharP (Algebra5 G) 5:=
    charP_of_injective_algebraMap (algebraMap (ZMod 5) (Algebra5 G)).injective 5
  have five:(X^5).coeff z=0:=by
    dsimp only [X,mask];rw [sum_pow_char 5]
    simp only [AddMonoidAlgebra.single_pow,one_pow,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,
      AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
    apply sum_eq_zero;intro a ha;apply if_neg
    exact fun he=>out (mem_image.mpr ⟨a,ha,he⟩)
  have law:X*P=φ (2*k*(k^2+e+3))*J+φ (4+3*(k+e))*(X*N)+(X*N)*point s+(X*N)*point (-s)+
      φ (L^2+8+L)*X+φ (4*L)*(X*point s)+φ (4*L)*(X*point (-s))+
      φ 6*(X*(point s)^2)+φ 6*(X*(point (-s))^2)-X^5:=by
    simpa only [φ,k,L,map_mul,map_add,map_pow,map_sub,map_natCast,map_ofNat] using parity_fourth_mask D s e bij size prof
  have h:=congrArg (fun M:Algebra5 G=>M.coeff z) law
  change ((mask 5 D)^5).coeff z=0 at five
  dsimp only [φ,X,P,N,J] at h
  simp only [AddMonoidAlgebra.coeff_add,AddMonoidAlgebra.coeff_sub,Finsupp.add_apply,Finsupp.sub_apply,
    scalar_coeff,point_sq,shift_coeff,dilated_coeff D bij.1,mask_product,mask_coeff,mem_univ,if_true,if_neg d0,
    if_neg d1,if_neg (show z+s∉D by simpa only [sub_neg_eq_add] using dm),if_neg d2,if_neg dm2,five,mul_zero,mul_one,sub_zero,add_zero,sub_neg_eq_add] at h
  have eq:((mixed D (doubled (doubled D)) z:ℕ):ZMod 5)=
      ((prediction D.card e (dilated D (z-s)) (dilated D z) (dilated D (z+s)):ℕ):ZMod 5):=by
    dsimp only [prediction];push_cast;exact h
  simpa only [ZMod.val_natCast] using congrArg ZMod.val eq

theorem six_translate_budget (D:Finset G) (s:G) (e:ℕ) (bij:Function.Bijective (fun x:G=>x+x))
    (size:D.card^2=2*Fintype.card G+2+e)
    (prof:∀ z,reps D z+diagonalReps D z=
      (if z=0 then D.card+e else 2)+(if z=s then 2 else 0)+(if z=-s then 2 else 0)) :
    (univ.filter (fun z=>mixed D (doubled (doubled D)) z%5≠
      prediction D.card e (dilated D (z-s)) (dilated D z) (dilated D (z+s))%5)).card≤6*D.card := by
  let sh (v:G):=D.image (fun x=>x+v)
  let L:=D.image (fun x=>5 • x)
  let W:=D∪sh s∪sh (-s)∪sh (s+s)∪sh (-s+-s)∪L
  apply (card_le_card (t:=W) ?_).trans
  · have sc (v:G):(sh v).card≤D.card:=card_image_le
    have lc:L.card≤D.card:=card_image_le
    have a:=card_union_le D (sh s)
    have b:=card_union_le (D∪sh s) (sh (-s))
    have c:=card_union_le (D∪sh s∪sh (-s)) (sh (s+s))
    have f:=card_union_le (D∪sh s∪sh (-s)∪sh (s+s)) (sh (-s+-s))
    have g:=card_union_le (D∪sh s∪sh (-s)∪sh (s+s)∪sh (-s+-s)) L
    dsimp only [W];have:=sc s;have:=sc (-s);have:=sc (s+s);have:=sc (-s+-s);omega
  intro z hz
  by_contra bad
  simp only [W,mem_union,not_or] at bad
  have miss (v:G) (h:z∉sh v):z-v∉D:=fun d=>h (mem_image.mpr ⟨_,d,sub_add_cancel ..⟩)
  exact (mem_filter.mp hz).2 (residue_off D s z e bij size prof bad.1.1.1.1.1
    (miss _ bad.1.1.1.1.2) (miss _ bad.1.1.1.2) (miss _ bad.1.1.2) (miss _ bad.1.2) bad.2)

#print axioms six_translate_budget
end Green33CrossDilation
