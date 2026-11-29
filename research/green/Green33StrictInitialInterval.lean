import Green33RepairCoreRows

/-! The distinct sums of m consecutive labels form an interval of length 2m−3. -/
open Finset
namespace Green33WeightedFrontier
open Green33ApproximateCovers
variable {M : ℕ+}

def natBlock (M : ℕ+) (a m : ℕ) : Finset (ZMod M) :=
  (range m).image (fun i => ((a+i:ℕ):ZMod M))

theorem natBlock_card {a m : ℕ} (room : a+m≤M.val) : (natBlock M a m).card=m := by
  unfold natBlock
  rw [card_image_of_injOn,card_range]
  intro i hi j hj eq
  have li := mem_range.mp hi
  have lj := mem_range.mp hj
  have same := congrArg ZMod.val eq
  change (((a+i:ℕ):ZMod M).val)=(((a+j:ℕ):ZMod M).val) at same
  rw [ZMod.val_natCast_of_lt (show a+i<M.val by omega),ZMod.val_natCast_of_lt (show a+j<M.val by omega)] at same
  omega

private theorem split_distinct (n j : ℕ) (bound : j<2*n+1) :
    ∃ x<n+2, ∃ y<n+2, x≠y ∧ x+y=1+j := by
  by_cases small : 1+j<n+2
  · exact ⟨0,by omega,1+j,small,by omega,by omega⟩
  · exact ⟨n+1,by omega,j-n,by omega,by omega,by omega⟩

theorem strict_initial (n : ℕ) (room : 2*n+2≤M.val) :
    strictSums (natBlock M 0 (n+2))=natBlock M 1 (2*n+1) := by
  ext z
  constructor
  · intro h
    obtain ⟨x,hx,y,hy,ne,rfl⟩ := mem_strictSums.mp h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    have il := mem_range.mp hi
    have jl := mem_range.mp hj
    have ij : i≠j := by rintro rfl; exact ne rfl
    have e : 1+(i+j-1)=i+j := by omega
    exact mem_image.mpr ⟨i+j-1,mem_range.mpr (by omega),by rw [e];simp⟩
  · intro h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    obtain ⟨x,xs,y,ys,ne,eq⟩ := split_distinct n j (mem_range.mp hj)
    have member {a : ℕ} (h : a<n+2) : (a:ZMod M)∈natBlock M 0 (n+2) :=
      mem_image.mpr ⟨a,mem_range.mpr h,by simp⟩
    apply mem_strictSums.mpr
    refine ⟨x,member xs,y,member ys,?_,?_⟩
    · intro same
      apply ne
      have v := congrArg ZMod.val same
      simpa only [ZMod.val_natCast_of_lt (show x<M.val by omega),ZMod.val_natCast_of_lt (show y<M.val by omega)] using v
    · change (x:ZMod M)+y=((1+j:ℕ):ZMod M)
      rw [←Nat.cast_add,eq]

#print axioms natBlock_card
#print axioms strict_initial
end Green33WeightedFrontier
