import Green39UniformAbelianBlocks

/-! # Repeated segment buffers in a quotient of a finite abelian group -/

open Finset Green39ExpansionQuotients Green39LowBoundarySegments
open scoped Classical Pointwise

namespace Green39RepeatedQuotientBuffers

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem many_segments (e : G) (c r : ℕ) :
    r • segment e c ⊆ segment e (r*(c-1)+1) := by
  induction r with
  | zero =>
    rw [zero_nsmul,zero_mul,zero_add]
    change ({0} : Finset G) ⊆ segment e 1
    exact singleton_subset_iff.mpr (mem_image.mpr ⟨0,by simp,zero_nsmul ..⟩)
  | succ r ih =>
    rw [succ_nsmul]
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hx
    obtain ⟨i,hi,rfl⟩ := (mem_image (s:=range (r*(c-1)+1)) (f:=fun i : ℕ => i • e)).mp (ih ha)
    obtain ⟨j,hj,rfl⟩ := (mem_image (s:=range c) (f:=fun i : ℕ => i • e)).mp hb
    refine mem_image.mpr ⟨i+j,mem_range.mpr ?_,add_nsmul ..⟩
    have h := mem_range.mp hi
    have h' := mem_range.mp hj
    rw [Nat.succ_mul]
    omega

theorem buffered (e : G) (W : Finset G) (cut : ((W.image fun w => w+e)\W).card ≤ 1) (c r : ℕ) :
    (W+(segment e c-segment e c)+r • segment e c).card ≤ W.card+(r+2)*(c-1) := by
  apply le_trans _ (grow e W cut ((r+2)*(c-1)))
  apply card_le_card_of_injOn (fun x : G => x+(c-1) • e)
  · intro x hx
    obtain ⟨u,hu,b,hb,rfl⟩ := mem_add.mp hx
    obtain ⟨w,hw,v,hv,rfl⟩ := mem_add.mp hu
    obtain ⟨a,ha,d,hd,rfl⟩ := mem_sub.mp hv
    obtain ⟨i,hi,rfl⟩ := (mem_image (f:=fun j : ℕ => j • e) (s:=range c)).mp ha
    obtain ⟨j,hj,rfl⟩ := (mem_image (f:=fun j : ℕ => j • e) (s:=range c)).mp hd
    obtain ⟨l,hl,rfl⟩ := (mem_image (f:=fun j : ℕ => j • e) (s:=range (r*(c-1)+1))).mp (many_segments e c r hb)
    have hi := mem_range.mp hi
    have hj := mem_range.mp hj
    have hl := mem_range.mp hl
    have le : j ≤ c-1 := by omega
    refine mem_add.mpr ⟨w,hw,(i+l+(c-1-j)) • e,mem_image.mpr ⟨_,mem_range.mpr ?_,rfl⟩,?_⟩
    · rw [Nat.add_mul]
      omega
    · rw [add_nsmul,add_nsmul,sub_nsmul e le]
      abel
  · intro x _ y _ h
    exact add_right_cancel h

theorem lift_many [Fintype G] (H : AddSubgroup G) (W P : Finset (G ⧸ H)) (r : ℕ) :
    lift H W+(lift H P-lift H P)+r • lift H P ⊆ lift H (W+(P-P)+r • P) := by
  classical
  have many (i : ℕ) : ∀ x∈i • lift H P,QuotientAddGroup.mk' H x ∈ i • P := by
    induction i with
    | zero => simp
    | succ i ih =>
      simp only [succ_nsmul]
      intro x hx
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hx
      rw [map_add]
      exact mem_add.mpr ⟨_,ih _ ha,_,(mem_lift ..).mp hb,rfl⟩
  intro x hx
  obtain ⟨u,hu,t,ht,rfl⟩ := mem_add.mp hx
  obtain ⟨w,hw,v,hv,rfl⟩ := mem_add.mp hu
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hv
  apply (mem_lift ..).mpr
  rw [map_add,map_add,map_sub]
  exact mem_add.mpr ⟨_,mem_add.mpr ⟨_,(mem_lift ..).mp hw,_,mem_sub.mpr ⟨_,(mem_lift ..).mp ha,
    _,(mem_lift ..).mp hb,rfl⟩,rfl⟩,_,many r _ ht,rfl⟩

#print axioms many_segments
#print axioms buffered
#print axioms lift_many

end Green39RepeatedQuotientBuffers
