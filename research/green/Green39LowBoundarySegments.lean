import Green39OneStepBoundaries

/-! # Growth by a cyclic segment from a one-point boundary -/

open Finset
open scoped Classical Pointwise

namespace Green39LowBoundarySegments
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def segment (e : G) (c : ℕ) : Finset G := (range c).image fun i : ℕ => i • e

theorem segment_card {e : G} {c : ℕ} (fit : c ≤ addOrderOf e) : (segment e c).card=c := by
  unfold segment
  rw [card_image_of_injOn,card_range]
  intro a ha b hb same
  exact nsmul_injOn_Iio_addOrderOf ((mem_range.mp ha).trans_le fit) ((mem_range.mp hb).trans_le fit) same

theorem grow (e : G) (W : Finset G) (cut : ((W.image fun t => t+e)\W).card ≤ 1) (j : ℕ) :
    (W+segment e (j+1)).card ≤ W.card+j := by
  induction j with
  | zero => simp [segment]
  | succ j ih =>
    let D := (W.image fun t => t+e)\W
    have sub : W+segment e (j+1+1) ⊆ (W+segment e (j+1)) ∪ D.image (fun t => t+j•e) := by
      intro x hx
      obtain ⟨w,hw,t,ht,rfl⟩ := mem_add.mp hx
      obtain ⟨i,hi,rfl⟩ := (mem_image (f:=fun i:ℕ => i•e) (s:=range (j+1+1))).mp ht
      have ii := mem_range.mp hi
      by_cases early : i<j+1
      · exact mem_union_left _ (mem_add.mpr ⟨w,hw,i•e,mem_image.mpr ⟨i,mem_range.mpr early,rfl⟩,rfl⟩)
      have eq : i=j+1 := by omega
      subst i
      have re : w+e+j•e=w+(j+1)•e := by rw [succ_nsmul];abel
      by_cases old : w+e∈W
      · exact mem_union_left _ (mem_add.mpr ⟨w+e,old,j•e,mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩,re⟩)
      · exact mem_union_right _ (mem_image.mpr ⟨w+e,mem_sdiff.mpr ⟨mem_image_of_mem _ hw,old⟩,re⟩)
    have cost : (D.image (fun t => t+j•e)).card ≤ 1 := card_image_le.trans cut
    exact (card_le_card sub).trans ((card_union_le ..).trans (by omega))

theorem buffered (e : G) (W : Finset G) (cut : ((W.image fun t => t+e)\W).card ≤ 1) (c : ℕ) :
    (W+(segment e c-segment e c)+segment e c).card ≤ W.card+3*(c-1) := by
  apply le_trans _ (grow e W cut (3*(c-1)))
  apply card_le_card_of_injOn (fun x : G => x+(c-1)•e)
  · intro x hx
    obtain ⟨u,hu,t,ht,rfl⟩ := mem_add.mp hx
    obtain ⟨w,hw,v,hv,rfl⟩ := mem_add.mp hu
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hv
    obtain ⟨i,hi,rfl⟩ := (mem_image (f:=fun i:ℕ => i•e) (s:=range c)).mp ha
    obtain ⟨l,hl,rfl⟩ := (mem_image (f:=fun i:ℕ => i•e) (s:=range c)).mp hb
    obtain ⟨j,hj,rfl⟩ := (mem_image (f:=fun i:ℕ => i•e) (s:=range c)).mp ht
    have hi := mem_range.mp hi
    have hl := mem_range.mp hl
    have hj := mem_range.mp hj
    have le : l≤c-1 := by omega
    refine mem_add.mpr ⟨w,hw,(i+j+(c-1-l))•e,mem_image.mpr ⟨_,mem_range.mpr (by omega),rfl⟩,?_⟩
    rw [add_nsmul,add_nsmul,sub_nsmul e le]
    abel
  · intro x _ y _ h;exact add_right_cancel h

#print axioms segment_card
#print axioms grow
#print axioms buffered

end Green39LowBoundarySegments
