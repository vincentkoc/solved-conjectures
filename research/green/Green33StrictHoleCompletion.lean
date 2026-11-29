import Green33RepairCoreRows

/-! A set with three different cyclic labels can complete each missing strict sum
by adding at most one new label. Coincident long and unit labels pay for their own diagonals. -/
open Finset
open scoped Pointwise
namespace Green33WeightedFrontier
open Green33ApproximateCovers
variable {M : ℕ+}

theorem exists_unequal_double (B : Finset (ZMod M)) (size : 3≤B.card) (z : ZMod M) :
    ∃ x∈B, x+x≠z := by
  by_contra! all
  have sub : B.image ZMod.val ⊆ {z.val/2,(z.val+M.val)/2} := by
    intro t ht
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    have eq := all x hx
    by_cases small : x.val+x.val<M.val
    · have h := ZMod.val_add_of_lt small
      rw [eq] at h
      exact mem_insert.mpr (Or.inl (by omega))
    · have h := ZMod.val_add_val_of_le (le_of_not_gt small)
      rw [eq] at h
      exact mem_insert.mpr (Or.inr (mem_singleton.mpr (by omega)))
  have cap := (card_le_card sub).trans (card_le_two ..)
  rw [card_image_of_injective _ (ZMod.val_injective M)] at cap
  omega

theorem complete_strict_holes (B : Finset (ZMod M)) (size : 3≤B.card) :
    ∃ C : Finset (ZMod M), B⊆C ∧ C.card≤B.card+(strictSums B)ᶜ.card ∧ strictSums C=univ := by
  classical
  choose w mem diff using exists_unequal_double B size
  let extra := (strictSums B)ᶜ.image (fun z => z-w z)
  refine ⟨B∪extra,subset_union_left,(card_union_le ..).trans (Nat.add_le_add_left card_image_le _),?_⟩
  apply eq_univ_of_forall
  intro z
  by_cases old : z∈strictSums B
  · obtain ⟨a,ha,b,hb,ab,eq⟩ := mem_strictSums.mp old
    exact mem_strictSums.mpr ⟨a,mem_union_left _ ha,b,mem_union_left _ hb,ab,eq⟩
  · refine mem_strictSums.mpr ⟨w z,mem_union_left _ (mem z),z-w z,
      mem_union_right _ (mem_image_of_mem _ (mem_compl.mpr old)),?_,by abel⟩
    intro same
    exact diff z (eq_sub_iff_add_eq.mp same)

theorem merged_core_holes (A U : Finset (ZMod M)) :
    (A∪U).card+(strictSums (A∪U))ᶜ.card≤A.card+U.card+(strictSums A∪(A+U))ᶜ.card := by
  let B := A∪U
  let R := strictSums A∪(A+U)
  have sub : (strictSums B)ᶜ ⊆ Rᶜ ∪ (A∩U).image (fun a => a+a) := by
    intro z hz
    have hole := mem_compl.mp hz
    by_cases row : z∈R
    · rcases mem_union.mp row with old|mixed
      · obtain ⟨a,ha,b,hb,ne,eq⟩ := mem_strictSums.mp old
        exact (hole (mem_strictSums.mpr ⟨a,mem_union_left _ ha,b,mem_union_left _ hb,ne,eq⟩)).elim
      · obtain ⟨a,ha,u,hu,rfl⟩ := mem_add.mp mixed
        by_cases same : a=u
        · subst u
          exact mem_union_right _ (mem_image_of_mem _ (mem_inter.mpr ⟨ha,hu⟩))
        · exact (hole (mem_strictSums.mpr ⟨a,mem_union_left _ ha,u,mem_union_right _ hu,same,rfl⟩)).elim
    · exact mem_union_left _ (mem_compl.mpr row)
  have count := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add_left card_image_le _))
  have budget := card_union_add_card_inter A U
  dsimp only [B,R] at count
  omega

#print axioms exists_unequal_double
#print axioms complete_strict_holes
#print axioms merged_core_holes
end Green33WeightedFrontier
