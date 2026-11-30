import Erdos722InvolutionFixedCounts

/-! Exact links of invariant blocks. Prescribing a few labelled points prescribes
every coset that meets them, including all partners under an involution. -/
namespace Erdos722.PrescribedInvolution
open Finset RegularPoisson RegularPacking
open scoped Classical
noncomputable section
variable {G : Type*} [Group G] [Fintype G]

def cosetTrace (H : Subgroup G) (S : Finset G) := S.image fun (x:G) => (x:G ⧸ H)

theorem contains_trace_iff (H : Subgroup G) (S : Finset G) (C : Finset (G ⧸ H)) :
    S⊆cosetUnion H C ↔ cosetTrace H S⊆C := by
  constructor
  · rintro inc z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    exact mem_cosetUnion.mp (inc hx)
  · intro inc x hx
    exact mem_cosetUnion.mpr (inc (mem_image_of_mem _ hx))

theorem trace_fibre_capacity (H : Subgroup G) (S : Finset G) :
    S.card≤(cosetTrace H S).card*Fintype.card H := by
  rw [←cosetUnion_card]
  exact card_le_card ((contains_trace_iff ..).mpr Subset.rfl)

theorem invariant_extensions_exact (H : Subgroup G) (S : Finset G) {m : ℕ}
    (fits : (cosetTrace H S).card≤m) :
    ((subgroupFixedBlocks H (m*Fintype.card H)).filter (S⊆·)).card =
      (Fintype.card (G ⧸ H)-(cosetTrace H S).card).choose (m-(cosetTrace H S).card) := by
  let Q := ((univ : Finset (G ⧸ H)).powersetCard m).filter (cosetTrace H S⊆·)
  have eq : (subgroupFixedBlocks H (m*Fintype.card H)).filter (S⊆·)=Q.image (cosetUnion H) := by
    ext A
    constructor
    · intro hA
      obtain ⟨fixed,sub⟩ := mem_filter.mp hA
      obtain ⟨size,stable⟩ := mem_filter.mp fixed
      have hu : cosetUnion H (cosetTrace H A)=A := reconstruct_invariant stable
      have card := cosetUnion_card H (cosetTrace H A)
      rw [hu,(mem_powersetCard.mp size).2] at card
      have sz : (cosetTrace H A).card=m := Nat.eq_of_mul_eq_mul_right Fintype.card_pos card.symm
      exact mem_image.mpr ⟨cosetTrace H A,mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨subset_univ _,sz⟩,(contains_trace_iff H S _).mp (hu.symm ▸ sub)⟩,hu⟩
    · intro hA
      obtain ⟨C,hC,rfl⟩ := mem_image.mp hA
      obtain ⟨sz,haveS⟩ := mem_filter.mp hC
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
        (cosetUnion_card H C).trans (by rw [(mem_powersetCard.mp sz).2])⟩,invariant_cosetUnion H C⟩,
        (contains_trace_iff H S C).mpr haveS⟩
  rw [eq,card_image_of_injective _ (cosetUnion_injective H)]
  simpa only [Q,card_univ] using card_filter_powersetCard_subset (cosetTrace H S)
    (univ : Finset (G ⧸ H)) m (subset_univ _) fits

theorem involution_extensions_bound {s : G} (order : orderOf s=2) (S : Finset G) (r : ℕ) :
    ((fixedBlocks s (2*r)).filter (S⊆·)).card ≤ (Fintype.card G)^((2*r-S.card)/2) := by
  let H := Subgroup.zpowers s
  have sz : Fintype.card H=2 := Fintype.card_zpowers.trans order
  let C := cosetTrace H S
  have hS : S.card≤C.card*2 := sz ▸ trace_fibre_capacity H S
  rw [fixedBlocks_zpowers]
  change ((subgroupFixedBlocks H (2*r)).filter (S⊆·)).card≤_
  conv_lhs => rw [show 2*r=r*Fintype.card H by rw [sz,mul_comm]]
  by_cases fit : C.card≤r
  · rw [invariant_extensions_exact H S fit]
    have small : Fintype.card (G ⧸ H)≤Fintype.card G :=
      Fintype.card_le_of_surjective _ (QuotientGroup.mk_surjective (s:=H))
    calc
      _ ≤ (Fintype.card (G ⧸ H)-C.card)^(r-C.card) := Nat.choose_le_pow _ _
      _ ≤ (Fintype.card G)^(r-C.card) := Nat.pow_le_pow_left (by omega) _
      _ ≤ _ := Nat.pow_le_pow_right Fintype.card_pos (by omega)
  · have empty : ((subgroupFixedBlocks H (r*Fintype.card H)).filter (S⊆·))=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro A hA
      obtain ⟨fixed,inc⟩ := mem_filter.mp hA
      obtain ⟨size,stable⟩ := mem_filter.mp fixed
      have hu : cosetUnion H (cosetTrace H A)=A := reconstruct_invariant stable
      have card := cosetUnion_card H (cosetTrace H A)
      rw [hu,(mem_powersetCard.mp size).2] at card
      apply fit
      exact (card_le_card ((contains_trace_iff H S _).mp (hu.symm ▸ inc))).trans_eq
        (Nat.eq_of_mul_eq_mul_right Fintype.card_pos card.symm)
    simp [empty]

#print axioms cosetTrace
#print axioms contains_trace_iff
#print axioms trace_fibre_capacity
#print axioms invariant_extensions_exact
#print axioms involution_extensions_bound
end
end Erdos722.PrescribedInvolution
