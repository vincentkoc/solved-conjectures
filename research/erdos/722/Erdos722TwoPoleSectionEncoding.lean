import FormalConjectures.ErdosProblems.«722»
import Mathlib.Data.Finset.Sum

/-! Delete two labelled points. The traces of blocks are distinct because
each still contains at least three points. -/
namespace Erdos722.FortyOneCompletion
open Finset
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

def lift (D : Finset (Finset X)) (tags : Finset X → Finset Bool) : Finset (Finset (X ⊕ Bool)) :=
  D.image fun B ↦ B.disjSum (tags B)

def traces (H : Finset (Finset (X ⊕ Bool))) : Finset (Finset X) := H.image toLeft

omit [Fintype X] [DecidableEq X] in
theorem sections_subset {A B : Finset X} {S R : Finset Bool} :
    A.disjSum S⊆B.disjSum R ↔ A⊆B ∧ S⊆R := by
  constructor
  · intro h
    exact ⟨fun x hx ↦ inl_mem_disjSum.mp (h (inl_mem_disjSum.mpr hx)),fun x hx ↦
      inr_mem_disjSum.mp (h (inr_mem_disjSum.mpr hx))⟩
  · exact fun h ↦ disjSum_mono h.1 h.2

omit [Fintype X] in
theorem lift_member {D : Finset (Finset X)} {tags : Finset X → Finset Bool} {B : Finset X} (h : B∈D) :
    B.disjSum (tags B)∈lift D tags := mem_image.mpr ⟨B,h,rfl⟩

omit [Fintype X] in
theorem lift_iff (D : Finset (Finset X)) (tags : Finset X → Finset Bool) :
    (lift D tags).IsBlockDesign 3 5 ↔
      (∀ B∈D,B.card+(tags B).card=5) ∧ ∀ (A : Finset X) (S : Finset Bool),
        A.card+S.card=3 → ∃! B,B∈D ∧ A⊆B ∧ S⊆tags B := by
  constructor
  · intro design
    refine ⟨fun B h ↦ by simpa using design.1 _ (lift_member (tags:=tags) h),?_⟩
    intro A S size
    obtain ⟨C,⟨hc,sub⟩,unique⟩ := design.2 (A.disjSum S) (by simpa using size)
    obtain ⟨B,hB,rfl⟩ := mem_image.mp hc
    have incl := sections_subset.mp sub
    refine ⟨B,⟨hB,incl⟩,?_⟩
    rintro V ⟨hv,va,vs⟩
    have eq := unique (V.disjSum (tags V)) ⟨lift_member hv,sections_subset.mpr ⟨va,vs⟩⟩
    exact (disjSum_inj.mp eq).1
  · rintro ⟨uniform,rows⟩
    constructor
    · intro C hc
      obtain ⟨B,hB,rfl⟩ := mem_image.mp hc
      simpa using uniform B hB
    · intro T card
      obtain ⟨B,⟨hb,tl,tr⟩,unique⟩ := rows T.toLeft T.toRight (card_toLeft_add_card_toRight.trans card)
      have eq := toLeft_disjSum_toRight (u:=T)
      refine ⟨B.disjSum (tags B),⟨lift_member hb,eq ▸ sections_subset.mpr ⟨tl,tr⟩⟩,?_⟩
      rintro C ⟨hc,tc⟩
      obtain ⟨V,hv,rfl⟩ := mem_image.mp hc
      have sub := sections_subset.mp (eq.symm ▸ tc : T.toLeft.disjSum T.toRight⊆V.disjSum (tags V))
      rw [unique V ⟨hv,sub⟩]

omit [Fintype X] [DecidableEq X] in
theorem trace_size {H : Finset (Finset (X ⊕ Bool))} (design : H.IsBlockDesign 3 5)
    {B : Finset (X ⊕ Bool)} (mem : B∈H) : 3≤B.toLeft.card := by
  have size := (card_toLeft_add_card_toRight (u:=B)).trans (design.1 B mem)
  have bound := card_le_univ B.toRight
  simp only [Fintype.card_bool] at bound
  omega

omit [Fintype X] [DecidableEq X] in
theorem trace_injective {H : Finset (Finset (X ⊕ Bool))} (design : H.IsBlockDesign 3 5)
    {B C : Finset (X ⊕ Bool)} (hb : B∈H) (hc : C∈H) (same : B.toLeft=C.toLeft) : B=C := by
  obtain ⟨T,sub,card⟩ := exists_subset_card_eq (n:=3) (trace_size design hb)
  let S := T.disjSum (∅ : Finset Bool)
  have size : S.card=3 := by simp [S,card]
  have first : S⊆B := toLeft_disjSum_toRight (u:=B) ▸ disjSum_mono sub (empty_subset _)
  have sec : S⊆C := toLeft_disjSum_toRight (u:=C) ▸ disjSum_mono (same ▸ sub) (empty_subset _)
  exact (design.2 S size).unique ⟨hb,first⟩ ⟨hc,sec⟩

omit [Fintype X] in
theorem recover_tags {H : Finset (Finset (X ⊕ Bool))} (design : H.IsBlockDesign 3 5) :
    ∃ tags : Finset X → Finset Bool,lift (traces H) tags=H := by
  let witness (A : Finset X) (h : A∈traces H) := (mem_image.mp h).choose
  let tags (A : Finset X) := if h : A∈traces H then (witness A h).toRight else ∅
  have spec (C : Finset (X ⊕ Bool)) (hC : C∈H) : tags C.toLeft=C.toRight := by
    have mem : C.toLeft∈traces H := mem_image.mpr ⟨C,hC,rfl⟩
    have data := (mem_image.mp mem).choose_spec
    have eq := trace_injective design data.1 hC data.2
    simp [tags,mem,witness,eq]
  refine ⟨tags,?_⟩
  ext C
  constructor
  · intro mem
    obtain ⟨A,hA,rfl⟩ := mem_image.mp mem
    obtain ⟨V,hV,rfl⟩ := mem_image.mp hA
    rwa [spec V hV,toLeft_disjSum_toRight]
  · intro hC
    exact mem_image.mpr ⟨C.toLeft,mem_image.mpr ⟨C,hC,rfl⟩,by rw [spec C hC,toLeft_disjSum_toRight]⟩

#print axioms lift
#print axioms traces
#print axioms sections_subset
#print axioms lift_member
#print axioms lift_iff
#print axioms trace_size
#print axioms trace_injective
#print axioms recover_tags
end
end Erdos722.FortyOneCompletion
