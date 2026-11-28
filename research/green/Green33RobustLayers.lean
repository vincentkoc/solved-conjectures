import Green33OddRowSlides

/-! Which full quotient rows survive every independent translation of the layers. -/
open Finset Green33LayerSlides
open scoped Pointwise
namespace Green33RobustLayers
variable {H:Type*} [AddCommGroup H] [DecidableEq H] [Fintype H]

/-- A row of an odd quotient survives all slides exactly when one unordered
pair of its layers already covers the entire row. No division by two in the
kernel is needed. -/
theorem row_all_iff {m:ℕ+} (odd:Odd m.val) (π:H→+ZMod m) (T:Finset H)
    (c:ZMod m) (t:H) (row:π t=c+c) :
    (∀ (x:π.ker) (h:ZMod m→π.ker), t+(x:H)∈displaced π T h+displaced π T h) ↔
      (layer π T c+layer π T c).card=Fintype.card π.ker ∨
      ∃ z:positiveHalf m, (layer π T (c+z.val)+layer π T (c-z.val)).card=Fintype.card π.ker := by
  classical
  have law:=odd_row_misses odd π T c t row
  have all_iff : (∀ (x:π.ker) (h:ZMod m→π.ker), t+(x:H)∈displaced π T h+displaced π T h) ↔
      (univ.filter fun p:π.ker×(ZMod m→π.ker) =>
        t+(p.1:H)∉displaced π T p.2+displaced π T p.2).card=0 := by
    simp [card_eq_zero,filter_eq_empty_iff,Prod.forall]
  have cell (i j:ZMod m) (ij:π t=i+j) :
      (rowSupport π T t i j)ᶜ.card=0 ↔ (layer π T i+layer π T j).card=Fintype.card π.ker := by
    rw [card_eq_zero,compl_eq_empty_iff,←card_eq_iff_eq_univ,rowSupport_card π T t i j ij]
  have nz:(Fintype.card π.ker)^((positiveHalf m).card+1)≠0 := by positivity
  rw [all_iff,law,mul_eq_zero,mul_eq_zero,prod_eq_zero_iff,cell c c row]
  simp only [nz,false_or,mem_univ,true_and]
  apply or_congr_right
  apply exists_congr
  intro z
  exact cell _ _ (row.trans (by abel))
#print axioms row_all_iff

/-- Every translation is independent and stays inside the same quotient fibre. -/
def Robust {m:ℕ+} (π:H→+ZMod m) (T:Finset H) : Prop :=
  ∀ h:ZMod m→π.ker, displaced π T h+displaced π T h=univ

theorem robust_iff_rows {m:ℕ+} (odd:Odd m.val) (π:H→+ZMod m) (onto:Function.Surjective π)
    (T:Finset H) : Robust π T ↔ ∀ c:ZMod m,
      (layer π T c+layer π T c).card=Fintype.card π.ker ∨
      ∃ z:positiveHalf m,(layer π T (c+z.val)+layer π T (c-z.val)).card=Fintype.card π.ker := by
  constructor
  · intro robust c
    obtain ⟨t,row⟩:=onto (c+c)
    apply (row_all_iff odd π T c t row).mp
    intro x h
    rw [robust h]
    exact mem_univ _
  · intro rows h
    apply eq_univ_of_forall
    intro t
    obtain ⟨c,eq⟩:=(doubleEquiv odd).surjective (π t)
    have row:π t=c+c:=eq.symm
    simpa using (row_all_iff odd π T c t row).mpr (rows c) 0 h
#print axioms robust_iff_rows


variable {C:Type*} [AddCommGroup C] [DecidableEq C] (π:H→+C) (s:C→H) (right:Function.RightInverse s π)

/-- Coordinates of one layer in the kernel relative to an arbitrary section. -/
def piece (T:Finset H) (c:C) : Finset π.ker :=
  univ.filter fun x => s c+(x:H)∈T

omit [DecidableEq C] [Fintype H] [DecidableEq H] in
include right in
private theorem label (c:C) (x:π.ker) : π (s c+(x:H))=c := by
  rw [map_add,right c,AddMonoidHom.mem_ker.mp x.property,add_zero]

include right in
theorem layer_image (T:Finset H) (c:C) :
    layer π T c=(piece π s T c).image (fun x:π.ker => s c+(x:H)) := by
  ext a
  constructor
  · intro ha
    obtain ⟨ha,eq⟩:=mem_filter.mp ha
    let x:π.ker:=⟨a-s c,by simp [AddMonoidHom.mem_ker,eq,right c]⟩
    have id:s c+(x:H)=a:=by dsimp [x];abel
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,id ▸ ha⟩,id⟩
  · intro ha
    obtain ⟨x,hx,rfl⟩:=mem_image.mp ha
    exact mem_filter.mpr ⟨(mem_filter.mp hx).2,label π s right c x⟩

include right in
theorem layer_card (T:Finset H) (c:C) : (layer π T c).card=(piece π s T c).card := by
  rw [layer_image π s right]
  exact card_image_of_injective _ (fun _ _ eq => Subtype.ext (add_left_cancel eq))

include right in
theorem cell_card (T:Finset H) (i j:C) :
    (layer π T i+layer π T j).card=(piece π s T i+piece π s T j).card := by
  have eq:layer π T i+layer π T j=(piece π s T i+piece π s T j).image
      (fun z:π.ker => (s i+s j)+(z:H)) := by
    rw [layer_image π s right T i,layer_image π s right T j]
    ext a
    constructor
    · intro ha
      obtain ⟨_,hi,_,hj,rfl⟩:=mem_add.mp ha
      obtain ⟨x,hx,rfl⟩:=mem_image.mp hi
      obtain ⟨y,hy,rfl⟩:=mem_image.mp hj
      exact mem_image.mpr ⟨x+y,add_mem_add hx hy,by simp only [AddSubgroup.coe_add];abel⟩
    · intro ha
      obtain ⟨_,hz,rfl⟩:=mem_image.mp ha
      obtain ⟨x,hx,y,hy,rfl⟩:=mem_add.mp hz
      exact mem_add.mpr ⟨_,mem_image_of_mem _ hx,_,mem_image_of_mem _ hy,by simp only [AddSubgroup.coe_add];abel⟩
  rw [eq]
  exact card_image_of_injective _ (fun _ _ eq => Subtype.ext (add_left_cancel eq))

private theorem third_labels (z:positiveHalf (3:ℕ+)) : z.val=1 := by
  have count:=half_count (m:=3) (show Odd (3:ℕ) from ⟨1,rfl⟩)
  have small:(positiveHalf 3).card ≤ 1:=by change 1+2*(positiveHalf 3).card=3 at count;omega
  apply card_le_one.mp small z.val z.property (1:ZMod 3)
  exact mem_filter.mpr ⟨mem_univ _,show (1:ZMod 3).val<(-(1:ZMod 3)).val by decide⟩

/-- In each of the three rows, the diagonal layer or the opposite pair must
fill the kernel. This criterion uses the original layers in section coordinates. -/
theorem thirds_iff (π:H→+ZMod 3) (onto:Function.Surjective π) (s:ZMod 3→H)
    (right:Function.RightInverse s π) (T:Finset H) :
    Robust (m:=3) π T ↔ ∀ c:ZMod 3,
      piece π s T c+piece π s T c=univ ∨
      piece π s T (c+1)+piece π s T (c-1)=univ := by
  rw [robust_iff_rows (m:=3) (show Odd (3:ℕ) from ⟨1,rfl⟩) π onto T]
  apply forall_congr'
  intro c
  have cell (i j:ZMod (3:ℕ+)) :
      (layer π T i+layer π T j).card=Fintype.card π.ker ↔ piece π s T i+piece π s T j=univ := by
    rw [cell_card π s right T i j,card_eq_iff_eq_univ]
  apply or_congr (cell c c)
  constructor
  · rintro ⟨z,p⟩
    rw [third_labels z] at p
    exact (cell _ _).mp p
  · intro p
    exact ⟨⟨1,mem_filter.mpr ⟨mem_univ _,show (1:ZMod 3).val<(-(1:ZMod 3)).val by decide⟩⟩,(cell _ _).mpr p⟩
#print axioms layer_card
#print axioms cell_card
#print axioms thirds_iff

/-- Reassemble arbitrary kernel subsets in the prescribed quotient layers. -/
def assemble (B:C→Finset π.ker) : Finset H :=
  univ.filter fun a => ((sectionCoordinates π s right).symm a).2∈B (π a)

theorem piece_assemble (B:C→Finset π.ker) (c:C) :
    piece π s (assemble π s right B) c=B c := by
  ext z
  have eq:s c+(z:H)=sectionCoordinates π s right (c,z):=rfl
  simp only [piece,assemble,mem_filter,mem_univ,true_and,label π s right c z]
  rw [eq,Equiv.symm_apply_apply]

include right in
theorem piece_total [Fintype C] (T:Finset H) :
    ∑ c:C,(piece π s T c).card=T.card := by
  simp_rw [←layer_card π s right T]
  simpa [layer] using sum_card_fiberwise_eq_card_filter T (univ:Finset C) π
#print axioms piece_assemble
#print axioms piece_total

end Green33RobustLayers
