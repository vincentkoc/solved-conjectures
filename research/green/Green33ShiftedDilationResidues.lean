import Green33FourthDilatedMask

/-! The fourth-dilation count at ordinary sites is determined modulo
five by the two shifted second-dilation counts. -/
namespace Green33FifthDeficit
open Finset Green33SparseReflection Green33BipartiteEnergy Green33DilatedProfile Green33Multiplicity Green33ReflectionRigidity
open scoped Classical
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
variable {G:Type} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem two_shift_residues (D:Finset G) (s:G) (bij:Function.Bijective (fun x:G=>x+x))
    (phase:(D.card:ZMod 5)=2) (order:(Fintype.card G:ZMod 5)=1)
    (profile:∀ z,reps D z+diagonalReps D z=
        (if z=0 then D.card else 2)+(if z=s then 2 else 0)+(if z=-s then 2 else 0)) :
    let f:=dilated D
    let g:=mixed D (doubled (doubled D))
    (univ.filter (fun z=>g z%5≠(3+f (z-s)+f (z+s))%5)).card≤4*D.card := by
  let X:=mask 5 D
  let B:=D.image (fun x=>x+(s+s))
  let C:=D.image (fun x=>x+(-s+-s))
  let L:=D.image (fun x=>5 • x)
  let W:=B∪C∪D∪L
  let _ : CharP (Algebra5 G) 5:=
    charP_of_injective_algebraMap (algebraMap (ZMod 5) (Algebra5 G)).injective 5
  have cg (z:G) (no:z∉W) :
      (mixed D (doubled (doubled D)) z:ZMod 5)=3+dilated D (z-s)+dilated D (z+s):=by
    have nb:z∉B:=fun h=>no (mem_union_left _ (mem_union_left _ (mem_union_left _ h)))
    have nc:z∉C:=fun h=>no (mem_union_left _ (mem_union_left _ (mem_union_right _ h)))
    have nd:z∉D:=fun h=>no (mem_union_left _ (mem_union_right _ h))
    have nl:z∉L:=fun h=>no (mem_union_right _ h)
    have bmiss:z-(s+s)∉D:=fun h=>nb (mem_image.mpr ⟨_,h,sub_add_cancel ..⟩)
    have cmiss:z-(-s+-s)∉D:=fun h=>nc (mem_image.mpr ⟨_,h,sub_add_cancel ..⟩)
    have five:(X^5).coeff z=0:=by
      dsimp only [X,mask];rw [sum_pow_char 5]
      simp only [AddMonoidAlgebra.single_pow,one_pow,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply,
        AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
      apply sum_eq_zero;intro a ha;apply if_neg
      exact fun he=>nl (mem_image.mpr ⟨a,ha,he⟩)
    have law:=congrArg (fun M:Algebra5 G=>M.coeff z) (fourth_mask D s bij phase order profile)
    have three (M:Algebra5 G):3*M=M+M+M:=by ring
    change ((mask 5 D)^5).coeff z=0 at five
    simpa only [three,AddMonoidAlgebra.coeff_add,AddMonoidAlgebra.coeff_sub,Finsupp.add_apply,Finsupp.sub_apply,
      point_sq,shift_coeff,dilated_coeff D bij.1,mask_product,mask_coeff,mem_univ,if_true,if_neg bmiss,
      if_neg cmiss,if_neg nd,five,sub_zero,add_zero,zero_add,sub_neg_eq_add,show (1+1+1:ZMod 5)=3 by decide] using law
  apply (card_le_card (t:=W) ?_).trans
  · have bu:B.card≤D.card:=card_image_le
    have cu:C.card≤D.card:=card_image_le
    have lu:L.card≤D.card:=card_image_le
    have x:=card_union_le B C
    have y:=card_union_le (B∪C) D
    have z:=card_union_le (B∪C∪D) L
    dsimp [W];omega
  intro z hz
  by_contra no
  apply (mem_filter.mp hz).2
  have h: ((mixed D (doubled (doubled D)) z:ℕ):ZMod 5)=((3+dilated D (z-s)+dilated D (z+s):ℕ):ZMod 5):=by
    push_cast;exact cg z no
  simpa only [ZMod.val_natCast] using congrArg ZMod.val h

#print axioms two_shift_residues
end Green33FifthDeficit
