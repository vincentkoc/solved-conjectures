import Erdos722RegularBlockCosets

/-! Counts of uniform blocks invariant under right multiplication by a subgroup. -/
namespace Erdos722.RegularPoisson
open Finset Equiv
open scoped Classical Pointwise
noncomputable section
variable {G : Type*} [Group G] [Fintype G]

def cosetUnion (H : Subgroup G) (C : Finset (G ⧸ H)) : Finset G :=
  univ.filter fun x => (x : G ⧸ H) ∈ C

theorem mem_cosetUnion {H : Subgroup G} {C : Finset (G ⧸ H)} {x : G} :
    x ∈ cosetUnion H C ↔ (x : G ⧸ H) ∈ C := by simp [cosetUnion]

theorem cosetUnion_card (H : Subgroup G) (C : Finset (G ⧸ H)) :
    (cosetUnion H C).card = C.card * Fintype.card H := by
  let e := Subgroup.groupEquivQuotientProdSubgroup (s := H)
  have first (x : G) : (e x).1 = (x : G ⧸ H) := rfl
  have eq : (cosetUnion H C).map e.toEmbedding = C ×ˢ (univ : Finset H) := by
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
      exact mem_product.mpr ⟨mem_cosetUnion.mp hx,mem_univ _⟩
    · intro hz
      refine mem_map.mpr ⟨e.symm z,mem_cosetUnion.mpr ?_,e.apply_symm_apply _⟩
      rw [←first,e.apply_symm_apply]
      exact (mem_product.mp hz).1
  rw [←card_map (f:=e.toEmbedding),eq,card_product,card_univ]

theorem cosetUnion_injective (H : Subgroup G) : Function.Injective (cosetUnion H) := by
  intro U V eq
  ext z
  obtain ⟨x,rfl⟩ := Quotient.exists_rep z
  change (x : G ⧸ H) ∈ U ↔ (x : G ⧸ H) ∈ V
  rw [←mem_cosetUnion (H:=H) (C:=U) (x:=x),eq,mem_cosetUnion]

def invariantUnder (H : Subgroup G) (A : Finset G) : Prop :=
  ∀ x : G, ∀ h : H, x∈A ↔ x*(h:G)∈A

theorem invariant_cosetUnion (H : Subgroup G) (C : Finset (G ⧸ H)) :
    invariantUnder H (cosetUnion H C) := by
  intro x h
  rw [mem_cosetUnion,mem_cosetUnion]
  have eq : (x : G ⧸ H) = ((x*(h:G) : G) : G ⧸ H) := by
    apply QuotientGroup.eq.mpr
    simp
  rw [eq]

theorem reconstruct_invariant {H : Subgroup G} {A : Finset G} (stable : invariantUnder H A) :
    cosetUnion H (A.image fun (x : G) => (x : G ⧸ H)) = A := by
  ext x
  rw [mem_cosetUnion]
  constructor
  · intro hx
    obtain ⟨y,hy,eq⟩ := mem_image.mp hx
    have mem : y⁻¹*x∈H := QuotientGroup.eq.mp eq
    simpa using (stable y ⟨_,mem⟩).mp hy
  · exact mem_image_of_mem _

def subgroupFixedBlocks (H : Subgroup G) (k : ℕ) : Finset (Finset G) :=
  (univ.powersetCard k).filter (invariantUnder H)

theorem subgroupFixedBlocks_count (H : Subgroup G) (m : ℕ) :
    (subgroupFixedBlocks H (m * Fintype.card H)).card = (Fintype.card (G ⧸ H)).choose m := by
  let S := (univ : Finset (G ⧸ H)).powersetCard m
  have eq : subgroupFixedBlocks H (m * Fintype.card H) = S.image (cosetUnion H) := by
    ext A
    constructor
    · intro hA
      obtain ⟨size,stable⟩ := mem_filter.mp hA
      let C := A.image fun (x : G) => (x : G ⧸ H)
      have hu : cosetUnion H C = A := reconstruct_invariant stable
      have hc := cosetUnion_card H C
      rw [hu,(mem_powersetCard.mp size).2] at hc
      have cm : C.card=m := Nat.eq_of_mul_eq_mul_right Fintype.card_pos hc.symm
      exact mem_image.mpr ⟨C,mem_powersetCard.mpr ⟨subset_univ _,cm⟩,hu⟩
    · intro hA
      obtain ⟨C,hC,rfl⟩ := mem_image.mp hA
      apply mem_filter.mpr
      refine ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,invariant_cosetUnion H C⟩
      rw [cosetUnion_card,(mem_powersetCard.mp hC).2]
  rw [eq,card_image_of_injective _ (cosetUnion_injective H)]
  simp [S]

theorem subgroupFixedBlocks_bound (H : Subgroup G) (k d : ℕ) (positive : 0<d)
    (large : d≤Fintype.card H) :
    (subgroupFixedBlocks H k).card ≤ (Fintype.card G)^(k/d) := by
  by_cases inhabited : (subgroupFixedBlocks H k).Nonempty
  · obtain ⟨A,hA⟩ := inhabited
    obtain ⟨size,stable⟩ := mem_filter.mp hA
    let C := A.image fun (x : G) => (x : G ⧸ H)
    have hu : cosetUnion H C = A := reconstruct_invariant stable
    have val := cosetUnion_card H C
    rw [hu,(mem_powersetCard.mp size).2] at val
    have fit : C.card ≤ k/d := (Nat.le_div_iff_mul_le positive).mpr
      ((Nat.mul_le_mul_left C.card large).trans val.ge)
    have quo : Fintype.card (G ⧸ H) ≤ Fintype.card G :=
      Fintype.card_le_of_surjective _ (QuotientGroup.mk_surjective (s:=H))
    calc
      _ = (Fintype.card (G ⧸ H)).choose C.card := by rw [val,subgroupFixedBlocks_count]
      _ ≤ (Fintype.card (G ⧸ H))^C.card := Nat.choose_le_pow _ _
      _ ≤ (Fintype.card G)^C.card := Nat.pow_le_pow_left quo _
      _ ≤ _ := Nat.pow_le_pow_right Fintype.card_pos fit
  · simp [not_nonempty_iff_eq_empty.mp inhabited]

#print axioms subgroupFixedBlocks_bound

#print axioms subgroupFixedBlocks_count

#print axioms mem_cosetUnion
#print axioms cosetUnion_card
#print axioms cosetUnion_injective
#print axioms invariant_cosetUnion
#print axioms reconstruct_invariant
end
end Erdos722.RegularPoisson
