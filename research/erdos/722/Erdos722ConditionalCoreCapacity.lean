import Erdos722CommonCoreExposure

/-! A common core reduces the strength and block size of a conditional shadow by the same amount. -/
namespace Erdos722.BlockRefinements
open Finset Equiv
noncomputable section
variable {X : Type*} [DecidableEq X]

/-- A set of t points can belong to at most one member of this family. -/
def uniqueThrough (t : ℕ) (H : Finset (Finset X)) : Prop :=
  ∀ ⦃S A B : Finset X⦄, S.card=t → A∈H → B∈H → S⊆A → S⊆B → A=B

omit [DecidableEq X] in
theorem design_uniqueThrough {t k : ℕ} {H : Finset (Finset X)} (h : H.IsBlockDesign t k) : uniqueThrough t H :=
  fun _ _ _ hs ha hb sa sb => (h.2 _ hs).unique ⟨ha,sa⟩ ⟨hb,sb⟩

theorem core_shadow_capacity {t i b : ℕ} {H : Finset (Finset X)} (design : uniqueThrough t H)
    (S U : Finset X) (apart : Disjoint S U) (strength : S.card+i=t) (g : Perm X) :
    (((U.powersetCard b).filter fun B => (S∪B).map g.toEmbedding∈H).card)*b.choose i ≤
      U.card.choose i := by
  let L := (U.powersetCard b).filter fun B => (S∪B).map g.toEmbedding∈H
  have data {B} (hb : B∈L) := mem_filter.mp hb
  have embedded {B} (hb : B∈L) : B⊆U := (mem_powersetCard.mp (data hb).1).1
  have shapes : ∀ B∈L,B.card=b := fun B h => (mem_powersetCard.mp (data h).1).2
  have subs : L.biUnion (fun B => B.powersetCard i)⊆U.powersetCard i := by
    rintro T ht
    obtain ⟨B,hB,TB⟩ := mem_biUnion.mp ht
    exact mem_powersetCard.mpr ⟨(mem_powersetCard.mp TB).1.trans (embedded hB),(mem_powersetCard.mp TB).2⟩
  have seperate : (L:Set (Finset X)).PairwiseDisjoint (fun B => B.powersetCard i) := by
    intro B hB C hC ne
    apply disjoint_left.mpr
    intro T hTB hTC
    obtain ⟨tb,ct⟩ := mem_powersetCard.mp hTB
    have tc := (mem_powersetCard.mp hTC).1
    have dis := apart.mono_right (tb.trans (embedded hB))
    have st : ((S∪T).map g.toEmbedding).card=t := by rw [card_map,card_union_of_disjoint dis,ct,strength]
    have eq := design st (data hB).2 (data hC).2 (map_subset_map.mpr (union_subset_union_right tb))
      (map_subset_map.mpr (union_subset_union_right tc))
    have sc : S∪B=S∪C := map_injective g.toEmbedding eq
    apply ne
    ext j
    by_cases hj : j∈S
    · have no := disjoint_left.mp apart hj
      exact iff_of_false (fun h => no (embedded hB h)) (fun h => no (embedded hC h))
    · simpa only [mem_union,hj,false_or] using (show j∈S∪B ↔ j∈S∪C by rw [sc])
  have size := card_le_card subs
  rw [card_biUnion seperate,card_powersetCard] at size
  simp only [card_powersetCard] at size
  calc
    _ = ∑ _B∈L,b.choose i := by simp [L]
    _ = ∑ B∈L,B.card.choose i := sum_congr rfl fun B h => by rw [shapes B h]
    _ ≤ _ := size

theorem core_conditional_bound {U S A : Finset X} (apart : Disjoint S U) (ha : A⊆U)
    {t i : ℕ} {H : Finset (Finset X)} (design : uniqueThrough t H)
    (strength : S.card+i=t) (room : i≤A.card)
    (E : Finset (Perm X)) (stable : ∀ (u g : Perm X),(∀ x∉U,u x=x) → (g*u∈E ↔ g∈E)) :
    (U.card-i).choose (A.card-i)*(E.filter fun g => (S∪A).map g.toEmbedding∈H).card ≤ E.card := by
  have total := core_hit_count apart ha E stable H
  have cap := sum_le_sum (s:=E) (fun g _ => core_shadow_capacity (b:=A.card) design S U apart strength g)
  rw [←sum_mul,←total] at cap
  simp only [sum_const,nsmul_eq_mul] at cap
  apply Nat.le_of_mul_le_mul_right (c:=U.card.choose i) _ (Nat.choose_pos (room.trans (card_le_card ha)))
  calc
    _ = (U.card.choose i*(U.card-i).choose (A.card-i))*(E.filter fun g => (S∪A).map g.toEmbedding∈H).card := by ring
    _ = _ := by rw [←Nat.choose_mul room];ring
    _ ≤ _ := cap

#print axioms core_shadow_capacity
#print axioms core_conditional_bound
end
end Erdos722.BlockRefinements
