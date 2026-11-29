import Green33StrictFiberAssembly
import Green33NonunitRadix
import Green33ApproximateCovers

/-! A nonunit anchor repairs every missing label on the original
multiple of the seed order. No coprimality of the two orders is required. -/
namespace Green33AllCofactorRepair
open Finset Green33ApproximateCovers
open scoped Pointwise
variable {M P : ℕ+}

private theorem repair_pattern (A : Finset (ZMod M)) (a : A) (w : A→ℕ) (h d : ℕ) (dp : 0<d)
    (pair : ∀ i j:A,i≠j→∀ x:ℤ,∃ t<h,∃ u<h,∃ e:ℤ,
      x=(w i:ℤ)*t+(w j:ℤ)*u+P.val*e) :
    ∃ (label : A ⊕ ↥((strictSums A)ᶜ) → ZMod M) (sets : A ⊕ ↥((strictSums A)ᶜ) → Finset (ZMod P)),
      (∀ z,∃ i j,label i+label j=z ∧ ∀ y,∃ s∈sets i,∃ t∈sets j,s+t=y ∧
        ((label i ≠ label j ∨ s ≠ t) ∨ (label i=a.val ∧ label j=a.val ∧ y=0))) ∧
      ∑ i,(sets i).card ≤ A.card*h+(d-h)+(strictSums A)ᶜ.card*(P.val/d+Nat.gcd (w a) P.val) := by
  classical
  let E:=(strictSums A)ᶜ
  obtain ⟨R,rep,hR⟩:=separated_complement (w a) P.val d dp
  let len (i:A):=h+if i=a then d-h else 0
  let F (i:A):Finset (ZMod P):=(range (len i)).image (fun t:ℕ=>(w i:ZMod P)*(t:ZMod P))
  let label:A⊕E→ZMod M:=Sum.elim Subtype.val (fun u=>u.val-a.val)
  let sets:A⊕E→Finset (ZMod P):=Sum.elim F (fun _=>R)
  have basic (i:A) {t:ℕ} (ht:t<h) : (w i:ZMod P)*(t:ZMod P)∈F i:=
    mem_image.mpr ⟨t,mem_range.mpr (ht.trans_le (Nat.le_add_right ..)),rfl⟩
  refine ⟨label,sets,?_,?_⟩
  · intro z
    by_cases hz:z∈strictSums A
    · obtain ⟨i,hi,j,hj,ne,rfl⟩:=mem_strictSums.mp hz
      let i':A:=⟨i,hi⟩
      let j':A:=⟨j,hj⟩
      refine ⟨Sum.inl i',Sum.inl j',rfl,?_⟩
      intro x
      obtain ⟨t,ht,u,hu,e,eq⟩:=pair i' j' (fun h=>ne (congrArg Subtype.val h)) x.val
      have he:=congrArg (fun y:ℤ=>(y:ZMod P)) eq
      have zero : ((P.val:ℕ):ZMod P)=0:=ZMod.natCast_self _
      refine ⟨_,basic i' ht,_,basic j' hu,?_,Or.inl (Or.inl ne)⟩

      simpa only [Int.cast_natCast,Int.cast_add,Int.cast_mul,ZMod.natCast_zmod_val,zero,zero_mul,add_zero] using he.symm
    · let u:E:=⟨z,mem_compl.mpr hz⟩
      refine ⟨Sum.inl a,Sum.inr u,by change a.val+(z-a.val)=z;abel,?_⟩
      intro x
      obtain ⟨t,ht,r,hr,eq,only⟩:=rep x
      have cap : d≤len a:=by simp [len];omega
      refine ⟨_,mem_image.mpr ⟨t,mem_range.mpr (ht.trans_le cap),rfl⟩,r,hr,eq,?_⟩
      by_cases labels : a.val=z-a.val
      · by_cases same : (w a:ZMod P)*t=r
        · exact Or.inr ⟨rfl,labels.symm,only same⟩
        · exact Or.inl (Or.inr same)
      · exact Or.inl (Or.inl labels)
  · have total : ∑ i:A,len i=A.card*h+(d-h):=by simp [len,sum_add_distrib]
    have count : ∑ i:A,(F i).card≤A.card*h+(d-h):=by
      rw [←total]
      exact sum_le_sum (fun _ _=>card_image_le.trans_eq (card_range _))
    rw [Fintype.sum_sum_type]
    change (∑ i:A,(F i).card)+(∑ _:E,R.card)≤_
    simp only [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
    exact Nat.add_le_add count (Nat.mul_le_mul_left E.card hR)

theorem repaired_fibers (A : Finset (ZMod M)) (a : A) (w : A→ℕ) (h d : ℕ) (dp : 0<d)
    (pair : ∀ i j:A,i≠j→∀ x:ℤ,∃ t<h,∃ u<h,∃ e:ℤ,
      x=(w i:ℤ)*t+(w j:ℤ)*u+P.val*e) :
    ∃ B:Finset (ZMod (M*P)),B+B=univ ∧ B.card≤A.card*h+(d-h)+(strictSums A)ᶜ.card*(P.val/d+Nat.gcd (w a) P.val) := by
  obtain ⟨label,sets,gate,size⟩ := repair_pattern A a w h d dp pair
  obtain ⟨B,full,cap⟩ := assemble label sets (fun z => by
    obtain ⟨i,j,hit,digits⟩ := gate z
    refine ⟨i,j,hit,eq_univ_of_forall fun y => ?_⟩
    obtain ⟨s,hs,t,ht,eq,_⟩ := digits y
    exact mem_add.mpr ⟨s,hs,t,ht,eq⟩)
  exact ⟨B,full,cap.trans size⟩

theorem repaired_strict_fibers (A : Finset (ZMod M)) (a : A) (w : A→ℕ) (h d : ℕ) (dp : 0<d)
    (pair : ∀ i j:A,i≠j→∀ x:ℤ,∃ t<h,∃ u<h,∃ e:ℤ,
      x=(w i:ℤ)*t+(w j:ℤ)*u+P.val*e) (large : 2 < (M*P).val) :
    ∃ B:Finset (ZMod (M*P)),strictSums B=univ ∧ B.card≤A.card*h+(d-h)+(strictSums A)ᶜ.card*(P.val/d+Nat.gcd (w a) P.val)+2 := by
  obtain ⟨label,sets,gate,size⟩ := repair_pattern A a w h d dp pair
  obtain ⟨B,full,cap⟩ := assemble_strict a.val large label sets gate
  exact ⟨B,full,cap.trans (Nat.add_le_add_right size 2)⟩

#print axioms repaired_strict_fibers
#print axioms repaired_fibers
end Green33AllCofactorRepair
