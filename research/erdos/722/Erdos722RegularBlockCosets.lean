import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-! An invariant subset of a regular group action is recovered from its occupied cosets. -/
namespace Erdos722.RegularPacking
open Finset Equiv
open scoped Classical
noncomputable section
variable {G : Type*} [Group G]

private def rightPeriods (A : Finset G) : Subgroup G where
  carrier := {g | ∀ x, x∈A ↔ x*g∈A}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb x
    simpa only [mul_assoc] using (ha x).trans (hb (x*a))
  inv_mem' := by
    intro a ha x
    simpa using (ha (x*a⁻¹)).symm

private theorem generated_periods {A : Finset G} {g : G}
    (fixed : A.map (Equiv.mulRight g).toEmbedding=A) :
    Subgroup.zpowers g ≤ rightPeriods A := by
  apply Subgroup.zpowers_le.mpr
  intro x
  constructor
  · intro hx
    rw [←fixed]
    exact mem_map.mpr ⟨x,hx,rfl⟩
  · intro hx
    rw [←fixed] at hx
    obtain ⟨y,hy,eq⟩ := mem_map.mp hx
    change y*g=x*g at eq
    exact mul_right_cancel eq ▸ hy

def occupiedCosets (g : G) (A : Finset G) : Finset (G ⧸ Subgroup.zpowers g) :=
  A.image QuotientGroup.mk

theorem mem_of_occupied_coset {A : Finset G} {g x : G}
    (fixed : A.map (Equiv.mulRight g).toEmbedding=A) :
    (x : G ⧸ Subgroup.zpowers g) ∈ occupiedCosets g A ↔ x∈A := by
  constructor
  · intro h
    obtain ⟨y,hy,e⟩ := mem_image.mp h
    have hg : y⁻¹*x∈Subgroup.zpowers g := QuotientGroup.eq.mp e
    simpa using (generated_periods fixed hg y).mp hy
  · exact mem_image_of_mem _

theorem occupied_cosets_card [Fintype G] {A : Finset G} {g : G}
    (fixed : A.map (Equiv.mulRight g).toEmbedding=A) :
    (occupiedCosets g A).card * orderOf g = A.card := by
  classical
  let H := Subgroup.zpowers g
  let π : G → G ⧸ H := QuotientGroup.mk
  have count := card_eq_sum_card_image π A
  have each (c) (hc : c∈A.image π) : (A.filter (fun y => π y=c)).card=orderOf g := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
    let emb : H ↪ G := (Function.Embedding.subtype _).trans (Equiv.mulLeft x).toEmbedding
    have eq : (univ : Finset H).map emb=A.filter (fun y => π y=π x) := by
      ext y
      constructor
      · intro hy
        obtain ⟨u,_,rfl⟩ := mem_map.mp hy
        change x*(u:G)∈A.filter _
        refine mem_filter.mpr ⟨(generated_periods fixed u.property x).mp hx,?_⟩
        apply Eq.symm
        apply QuotientGroup.eq.mpr
        simp
      · intro hy
        obtain ⟨_,e⟩ := mem_filter.mp hy
        have hh : x⁻¹*y∈H := QuotientGroup.eq.mp e.symm
        refine mem_map.mpr ⟨⟨x⁻¹*y,hh⟩,mem_univ _,?_⟩
        change x*(x⁻¹*y)=y
        simp
    rw [←eq,card_map,card_univ]
    exact Fintype.card_zpowers
  rw [sum_congr rfl each,sum_const,nsmul_eq_mul,Nat.cast_id] at count
  exact count.symm

def fixedBlocks [Fintype G] (g : G) (k : ℕ) : Finset (Finset G) :=
  (univ.powersetCard k).filter fun A => A.map (Equiv.mulRight g).toEmbedding=A

theorem fixed_blocks_card_le [Fintype G] (g : G) (k : ℕ) :
    (fixedBlocks g k).card ≤ (Fintype.card G / orderOf g).choose (k / orderOf g) := by
  classical
  let H := Subgroup.zpowers g
  let Q := G ⧸ H
  have qcard : Fintype.card Q = Fintype.card G / orderOf g := by
    have h := Fintype.card_congr (Subgroup.groupEquivQuotientProdSubgroup (s:=H))
    change Fintype.card G = Fintype.card (Q × H) at h
    rw [Fintype.card_prod] at h
    have ch : Fintype.card H=orderOf g := Fintype.card_zpowers
    rw [ch] at h
    rw [h,Nat.mul_div_cancel _ (orderOf_pos g)]
  let target := (univ : Finset Q).powersetCard (k / orderOf g)
  have bounded : (fixedBlocks g k).card ≤ target.card := by
    apply card_le_card_of_injOn (occupiedCosets g)
    · intro A hA
      obtain ⟨ha,hfix⟩ := mem_filter.mp hA
      have sz : A.card=k := (mem_powersetCard.mp ha).2
      have c := (occupied_cosets_card hfix).trans sz
      exact mem_powersetCard.mpr ⟨subset_univ _, by rw [←c,Nat.mul_div_cancel _ (orderOf_pos g)]⟩
    · intro A hA B hB eq
      ext x
      rw [←mem_of_occupied_coset (mem_filter.mp hA).2,←mem_of_occupied_coset (mem_filter.mp hB).2,eq]
  simpa only [target,card_powersetCard,card_univ,qcard] using bounded

theorem order_dvd_of_fixed_block {g : G} {A : Finset G} [Fintype G]
    (fixed : A.map (Equiv.mulRight g).toEmbedding=A) : orderOf g ∣ A.card := by
  refine ⟨(occupiedCosets g A).card,?_⟩
  rw [←occupied_cosets_card fixed,mul_comm]

theorem fixed_blocks_empty [Fintype G] (g : G) {k : ℕ} (excluded : ¬orderOf g ∣ k) :
    fixedBlocks g k=∅ := by
  apply filter_eq_empty_iff.mpr
  intro A hA hfix
  have sz : A.card=k := (mem_powersetCard.mp hA).2
  exact excluded (sz ▸ order_dvd_of_fixed_block hfix)
#print axioms order_dvd_of_fixed_block
#print axioms fixed_blocks_empty

#print axioms fixed_blocks_card_le

#print axioms mem_of_occupied_coset
#print axioms occupied_cosets_card
end
end Erdos722.RegularPacking
