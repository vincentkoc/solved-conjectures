import Green33SidonCoreRows

/-! The differences with at least one endpoint in the Sidon subset. -/
namespace Green33SidonCore
open Finset
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def visible (I U : Finset G) :=
  ((I∪U).biUnion (backward I)) ∪ (U.biUnion (forward I))

private theorem neg_visible {I U : Finset G} {z : G} (h : z∈visible I U) : -z∈visible I U := by
  rcases mem_union.mp h with neg|pos
  · obtain ⟨u,hu,mem⟩ := mem_biUnion.mp neg
    obtain ⟨i,hi,eq⟩ := mem_image.mp mem
    rcases mem_union.mp hu with ui|uu
    · exact mem_union_left _ (mem_biUnion.mpr ⟨i,mem_union_left _ hi,
        mem_image.mpr ⟨u,ui,by rw [←eq];abel⟩⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨u,uu,mem_image.mpr ⟨i,hi,by rw [←eq];abel⟩⟩)
  · obtain ⟨u,hu,mem⟩ := mem_biUnion.mp pos
    obtain ⟨i,hi,eq⟩ := mem_image.mp mem
    exact mem_union_left _ (mem_biUnion.mpr ⟨u,mem_union_right _ hu,
      mem_image.mpr ⟨i,hi,by rw [←eq];abel⟩⟩)

private theorem reflect_overlap (I U : Finset G) (u : G) :
    (backward I u ∩ visible I U).card=(forward I u ∩ visible I U).card := by
  refine card_bij' (fun z _ => -z) (fun z _ => -z) ?_ ?_ (fun z _ => neg_neg z) (fun z _ => neg_neg z)
  · intro z hz
    obtain ⟨i,hi,eq⟩ := mem_image.mp (mem_inter.mp hz).1
    exact mem_inter.mpr ⟨mem_image.mpr ⟨i,hi,by rw [←eq];abel⟩,neg_visible (mem_inter.mp hz).2⟩
  · intro z hz
    obtain ⟨i,hi,eq⟩ := mem_image.mp (mem_inter.mp hz).1
    exact mem_inter.mpr ⟨mem_image.mpr ⟨i,hi,by rw [←eq];abel⟩,neg_visible (mem_inter.mp hz).2⟩

private theorem overlap_old (I U : Finset G) (si : IsSidon (I : Set G)) (u : G) (fresh : u∉U) :
    (forward I u ∩ visible I U).card≤2*((I∪U).filter fun a => u+a∈I+I).card+U.card := by
  let P := forward I u
  change (P ∩ (((I∪U).biUnion (backward I)) ∪ (U.biUnion (forward I)))).card≤_
  rw [inter_union_distrib_left,inter_biUnion,inter_biUnion]
  have old := card_union_le ((I∪U).biUnion (fun a=>P∩backward I a)) (U.biUnion (fun a=>P∩forward I a))
  apply old.trans
  apply Nat.add_le_add
  · apply card_biUnion_le.trans
    calc (∑ a∈I∪U,(P∩backward I a).card) ≤ ∑ a∈I∪U,if u+a∈I+I then 2 else 0 :=
           sum_le_sum fun a _ => opposite I si u a
         _ = _ := by simp only [card_filter,mul_sum,mul_ite,mul_one,mul_zero]
  · apply card_biUnion_le.trans
    calc (∑ a∈U,(P∩forward I a).card) ≤ ∑ _a∈U,1 :=
           sum_le_sum fun a ha => parallel I si (fun eq => fresh (eq ▸ ha))
         _ = _ := by simp

theorem visible_insert (I U : Finset G) (si : IsSidon (I : Set G)) (u : G) (fresh : u∉I∪U) :
    (visible I U).card+2*I.card ≤ (visible I (insert u U)).card+2*U.card+
      4*((insert u (I∪U)).filter fun a => u+a∈I+I).card := by
  let V := visible I U
  let P := forward I u
  let N := backward I u
  have grow : visible I (insert u U)=(P∪V)∪N := by
    ext z
    simp only [visible,V,P,N,union_insert,biUnion_insert,mem_union]
    tauto
  have left := overlap_old I U si u (fun h => fresh (mem_union_right _ h))
  have mirror := reflect_overlap I U u
  change (P∩V).card≤_ at left
  change (N∩V).card=(P∩V).card at mirror
  have self := opposite I si u u
  change (P∩N).card≤_ at self
  have union1 := card_union_add_card_inter P V
  have union2 := card_union_add_card_inter (P∪V) N
  have charge : ((P∪V)∩N).card≤(P∩N).card+(N∩V).card := by
    rw [union_inter_distrib_right,inter_comm V N]
    exact card_union_le ..
  have cp := forward_card I u
  have cn := backward_card I u
  change P.card=I.card at cp
  change N.card=I.card at cn
  rw [grow]
  change V.card+_≤_
  have inc : ((insert u (I∪U)).filter fun a => u+a∈I+I).card =
      ((I∪U).filter fun a => u+a∈I+I).card+(if u+u∈I+I then 1 else 0) := by
    by_cases hit : u+u∈I+I <;> simp [filter_insert,hit,fresh]
  rw [inc]
  by_cases hit : u+u∈I+I <;> simp only [hit,if_true,if_false] at self ⊢ <;> omega

#print axioms visible_insert
end Green33SidonCore
