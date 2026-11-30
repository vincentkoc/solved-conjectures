import Erdos722InvariantCosetEnumeration

/-! The fixed blocks of one involution and of two distinct involutions. -/
namespace Erdos722.RegularPoisson
open Finset Equiv RegularPacking
open scoped Classical
noncomputable section
variable {G : Type*} [Group G]

def blockPeriods (A : Finset G) : Subgroup G where
  carrier := {g | ∀ x, x∈A ↔ x*g∈A}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb x
    simpa only [mul_assoc] using (ha x).trans (hb (x*a))
  inv_mem' := by
    intro a ha x
    simpa using (ha (x*a⁻¹)).symm

theorem period_iff {A : Finset G} {g : G} :
    g∈blockPeriods A ↔ A.map (Equiv.mulRight g).toEmbedding=A := by
  constructor
  · intro h
    ext x
    constructor
    · intro mem
      obtain ⟨y,hy,rfl⟩ := mem_map.mp mem
      exact (h y).mp hy
    · intro hx
      apply mem_map.mpr
      refine ⟨x*g⁻¹,(h (x*g⁻¹)).mpr (by simpa using hx),?_⟩
      simp
  · intro h x
    constructor
    · intro hx
      rw [←h]
      exact mem_map.mpr ⟨x,hx,rfl⟩
    · intro hx
      rw [←h] at hx
      obtain ⟨y,hy,eq⟩ := mem_map.mp hx
      change y*g=x*g at eq
      exact mul_right_cancel eq ▸ hy

theorem invariant_iff_le {H : Subgroup G} {A : Finset G} :
    invariantUnder H A ↔ H≤blockPeriods A := by
  constructor
  · intro h g hg x
    exact h x ⟨g,hg⟩
  · intro h x g
    exact h g.property x

variable [Fintype G]

theorem fixedBlocks_zpowers (g : G) (k : ℕ) :
    fixedBlocks g k = subgroupFixedBlocks (Subgroup.zpowers g) k := by
  ext A
  simp only [fixedBlocks,subgroupFixedBlocks,mem_filter,invariant_iff_le,Subgroup.zpowers_le,period_iff]

theorem involution_fixed_count {g : G} (order : orderOf g=2) (m : ℕ) :
    (fixedBlocks g (2*m)).card = (Fintype.card G/2).choose m := by
  let H := Subgroup.zpowers g
  have sz : Fintype.card H=2 := Fintype.card_zpowers.trans order
  have eq := Fintype.card_congr (Subgroup.groupEquivQuotientProdSubgroup (s:=H))
  rw [Fintype.card_prod,sz] at eq
  have cq : Fintype.card (G ⧸ H) = Fintype.card G/2 := by omega
  rw [fixedBlocks_zpowers,show 2*m=m*Fintype.card H by rw [sz,mul_comm],subgroupFixedBlocks_count,cq]

theorem distinct_involutions_span_four {g h : G} (og : orderOf g=2) (oh : orderOf h=2) (ne : g≠h) :
    4 ≤ Fintype.card (Subgroup.closure ({g,h} : Set G)) := by
  let H := Subgroup.closure ({g,h} : Set G)
  have hg : g∈H := Subgroup.subset_closure (by simp)
  have hh : h∈H := Subgroup.subset_closure (by simp)
  have ng : g≠1 := fun eq => by simp [eq] at og
  have nh : h≠1 := fun eq => by simp [eq] at oh
  have square : g*g=1 := by simpa [og,pow_two] using pow_orderOf_eq_one g
  have nonunit : g*h≠1 := fun z => ne (mul_left_cancel (square.trans z.symm))
  have neqg : g*h≠g := fun z => nh (mul_left_cancel (z.trans (mul_one g).symm))
  have neqh : g*h≠h := fun z => ng (mul_right_cancel (z.trans (one_mul h).symm))
  let S : Finset H := {1,⟨g,hg⟩,⟨h,hh⟩,⟨g*h,H.mul_mem hg hh⟩}
  have count : S.card=4 := by
    simp [S, Subtype.ext_iff,ng.symm,nh.symm,nonunit.symm,ne,neqg.symm,neqh.symm]
  exact count ▸ S.card_le_univ

theorem two_involutions_fixed_bound {g h : G} (og : orderOf g=2) (oh : orderOf h=2)
    (ne : g≠h) (k : ℕ) :
    (fixedBlocks g k ∩ fixedBlocks h k).card ≤ (Fintype.card G)^(k/4) := by
  let H := Subgroup.closure ({g,h} : Set G)
  have sub : fixedBlocks g k ∩ fixedBlocks h k ⊆ subgroupFixedBlocks H k := by
    intro A ha
    obtain ⟨ga,ha⟩ := mem_inter.mp ha
    obtain ⟨size,ge⟩ := mem_filter.mp ga
    have he := (mem_filter.mp ha).2
    refine mem_filter.mpr ⟨size,invariant_iff_le.mpr ((Subgroup.closure_le (blockPeriods A)).mpr ?_)⟩
    exact Set.insert_subset (period_iff.mpr ge) (Set.singleton_subset_iff.mpr (period_iff.mpr he))
  exact (card_le_card sub).trans (subgroupFixedBlocks_bound H k 4 (by decide)
    (distinct_involutions_span_four og oh ne))

#print axioms distinct_involutions_span_four
#print axioms two_involutions_fixed_bound

#print axioms period_iff
#print axioms invariant_iff_le
#print axioms fixedBlocks_zpowers
#print axioms involution_fixed_count
end
end Erdos722.RegularPoisson
