import Green33ReflectionPowerWindow

/-! Completing a near-symmetric two-basis to an inverse-closed connection set. -/
namespace Green33PolynomialReflection
open Finset Green33ReflectionRigidity
open scoped Pointwise

theorem symmetric_completion {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
    (A : Finset G) (full : A+A=univ) (s c : G) (center : c+c=s) :
    ∃ T : Finset G, 0∉T ∧ -T=T ∧ insert 0 T+insert 0 T=univ ∧
      A.card≤T.card+1 ∧ T.card≤A.card+(A\reflectedPart A s).card := by
  let L := A.image fun x => x-c
  let R := A.image fun x => c-x
  let B := L∪R
  let T := B.erase 0
  have sym (x : G) : -x∈B ↔ x∈B := by
    rw [show (-x∈B) ↔ (-x∈L ∨ -x∈R) from mem_union]
    have switch (z:G) : -z∈L ↔ z∈R := by
      constructor
      · intro h
        obtain ⟨a,ha,eq⟩ := mem_image.mp h
        exact mem_image.mpr ⟨a,ha,by calc
          c-a = -(a-c) := by abel
          _ = z := by rw [eq,neg_neg]⟩
      · intro h
        obtain ⟨a,ha,eq⟩ := mem_image.mp h
        exact mem_image.mpr ⟨a,ha,by calc
          a-c = -(c-a) := by abel
          _ = -z := by rw [eq]⟩
    have switch' : -x∈R ↔ x∈L := by simpa only [neg_neg] using (switch (-x)).symm
    rw [switch,switch']
    exact or_comm.trans mem_union.symm
  have neg : -T=T := by
    ext x
    rw [mem_neg]
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact mem_erase.mpr ⟨neg_ne_zero.mpr (mem_erase.mp hy).1,(sym y).mpr (mem_erase.mp hy).2⟩
    · intro hx
      exact ⟨-x,mem_erase.mpr ⟨neg_ne_zero.mpr (mem_erase.mp hx).1,(sym x).mpr (mem_erase.mp hx).2⟩,neg_neg x⟩
  have embed (x:G) (hx:x∈L) : x∈insert 0 T := by
    by_cases hz : x=0
    · simp [hz]
    · exact mem_insert_of_mem (mem_erase.mpr ⟨hz,mem_union_left _ hx⟩)
  have cover : insert 0 T+insert 0 T=univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨a,ha,b,hb,eq⟩ := mem_add.mp (show x+s∈A+A by rw [full]; exact mem_univ _)
    exact mem_add.mpr ⟨a-c,embed _ (mem_image_of_mem _ ha),b-c,embed _ (mem_image_of_mem _ hb),
      by calc
        a-c+(b-c) = (a+b)-(c+c) := by abel
        _ = x := by rw [center,eq];abel⟩
  have size : L.card=A.card := card_image_of_injective _ (sub_left_injective (b:=c))
  have sub : R\L⊆(A\reflectedPart A s).image (fun x=>c-x) := by
    intro x hx
    obtain ⟨r,l⟩ := mem_sdiff.mp hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp r
    apply mem_image.mpr
    refine ⟨a,mem_sdiff.mpr ⟨ha,?_⟩,rfl⟩
    intro p
    exact l (mem_image.mpr ⟨s-a,(mem_filter.mp p).2,by rw [←center];abel⟩)
  have cap := (card_le_card sub).trans card_image_le
  have joined : B.card=L.card+(R\L).card := by
    have diff : B\L=R\L := by ext x;simp [B];tauto
    have b := card_sdiff_add_card_eq_card (show L⊆B from subset_union_left)
    rw [diff] at b
    omega
  have tl : T.card≤B.card := card_le_card (erase_subset ..)
  have bl : B.card≤T.card+1 := by
    rcases em (0∈B) with h|h
    · exact (card_erase_add_one h).symm.le
    · simp [T,erase_eq_of_notMem h]
  have lb : L.card≤B.card := card_le_card subset_union_left
  exact ⟨T,notMem_erase _ _,neg,cover,by omega,by omega⟩

#print axioms symmetric_completion
end Green33PolynomialReflection
