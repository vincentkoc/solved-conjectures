import Erdos722ConditionalSubsetCounts

/-! Double counting when the common part of two blocks is already fixed. -/
namespace Erdos722.BlockRefinements
open Finset Equiv
noncomputable section
variable {X : Type*} [DecidableEq X]

private theorem core_hits_eq {U S A B : Finset X} (apart : Disjoint S U)
    (ha : A⊆U) (hb : B⊆U) (eq : A.card=B.card)
    (E : Finset (Perm X)) (stable : ∀ (u g : Perm X),(∀ x∉U,u x=x) → (g*u∈E ↔ g∈E))
    (T : Finset (Finset X)) :
    (E.filter fun g => (S∪A).map g.toEmbedding∈T).card =
      (E.filter fun g => (S∪B).map g.toEmbedding∈T).card := by
  classical
  obtain ⟨u,fix,hAB⟩ := exists_perm_within ha hb eq
  have fs : S.map u.toEmbedding=S := by
    apply eq_of_subset_of_card_le _ (by simp)
    rintro x hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    simpa only [Equiv.toEmbedding_apply,fix y (disjoint_left.mp apart hy)] using hy
  have iden : (S∪A).map u.toEmbedding=S∪B := by rw [map_union,fs,hAB]
  let act (g : Perm X) := g*u
  have hit (g : Perm X) : (S∪A).map (act g).toEmbedding=(S∪B).map g.toEmbedding := by
    rw [←iden,map_map];rfl
  have bij : (E.filter fun g => (S∪B).map g.toEmbedding∈T).image act =
      E.filter fun g => (S∪A).map g.toEmbedding∈T := by
    ext g
    constructor
    · rintro h
      obtain ⟨σ,hσ,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨(stable u σ fix).mpr (mem_filter.mp hσ).1,
        (hit σ) ▸ (mem_filter.mp hσ).2⟩
    · intro hg
      let σ := g*u⁻¹
      have back : act σ=g := by simp [act,σ]
      refine mem_image.mpr ⟨σ,mem_filter.mpr ⟨(stable u σ fix).mp (by change act σ∈E;rw [back];exact (mem_filter.mp hg).1),?_⟩,back⟩
      rw [←hit,back]
      exact (mem_filter.mp hg).2
  rw [←bij,card_image_of_injective _ (show Function.Injective act from fun _ _ h => mul_right_cancel h)]

theorem core_hit_count {U S A : Finset X} (apart : Disjoint S U) (ha : A⊆U)
    (E : Finset (Perm X)) (stable : ∀ (u g : Perm X),(∀ x∉U,u x=x) → (g*u∈E ↔ g∈E))
    (T : Finset (Finset X)) :
    U.card.choose A.card*(E.filter fun g => (S∪A).map g.toEmbedding∈T).card =
      ∑ g∈E,((U.powersetCard A.card).filter fun B => (S∪B).map g.toEmbedding∈T).card := by
  let L := U.powersetCard A.card
  calc
    _ = ∑ _B∈L,(E.filter fun g => (S∪A).map g.toEmbedding∈T).card := by simp [L]
    _ = ∑ B∈L,(E.filter fun g => (S∪B).map g.toEmbedding∈T).card := by
      exact sum_congr rfl fun B hB => core_hits_eq apart ha (mem_powersetCard.mp hB).1
        (mem_powersetCard.mp hB).2.symm E stable T
    _ = ∑ B∈L,∑ g∈E,if (S∪B).map g.toEmbedding∈T then 1 else 0 := by simp
    _ = ∑ g∈E,∑ B∈L,if (S∪B).map g.toEmbedding∈T then 1 else 0 := sum_comm
    _ = _ := by simp [L]

#print axioms core_hit_count
end
end Erdos722.BlockRefinements
