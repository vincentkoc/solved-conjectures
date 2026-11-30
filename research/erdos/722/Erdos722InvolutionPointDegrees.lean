import Erdos722InvolutionUnionCounts
import Erdos722SteinerBlockContacts

/-! The union of the involution-fixed blocks has constant point degree. -/
namespace Erdos722.RegularPoisson
open Finset Equiv RegularPacking PoissonOverlap
open scoped Classical
noncomputable section
variable {G : Type*} [Group G] [Fintype G]

theorem involutionBlocks_uniform {A : Finset G} {k : ℕ} (ha : A∈involutionBlocks G k) :
    A.card=k := by
  obtain ⟨g,_,fixed⟩ := mem_biUnion.mp ha
  exact (mem_powersetCard.mp (mem_filter.mp fixed).1).2

theorem left_mem_involutionBlocks {A : Finset G} {k : ℕ} (ha : A∈involutionBlocks G k) (s : G) :
    A.map (Equiv.mulLeft s).toEmbedding∈involutionBlocks G k := by
  obtain ⟨g,hg,fixed⟩ := mem_biUnion.mp ha
  obtain ⟨size,eq⟩ := mem_filter.mp fixed
  refine mem_biUnion.mpr ⟨g,hg,mem_filter.mpr ⟨mem_powersetCard.mpr
    ⟨subset_univ _,by rw [card_map,(mem_powersetCard.mp size).2]⟩,?_⟩⟩
  have commute : (A.map (Equiv.mulLeft s).toEmbedding).map (Equiv.mulRight g).toEmbedding =
      (A.map (Equiv.mulRight g).toEmbedding).map (Equiv.mulLeft s).toEmbedding := by
    rw [map_map,map_map]
    congr 1
    ext x
    exact mul_assoc s x g
  rw [commute,eq]

theorem involution_degree_eq (k : ℕ) (x y : G) :
    pointLoad (involutionBlocks G k) x = pointLoad (involutionBlocks G k) y := by
  suffices mono : ∀ u v : G,pointLoad (involutionBlocks G k) u ≤ pointLoad (involutionBlocks G k) v from
    Nat.le_antisymm (mono x y) (mono y x)
  intro u v
  let s := v*u⁻¹
  let e := (Equiv.mulLeft s).toEmbedding
  apply card_le_card_of_injOn (map e)
  · intro A hA
    obtain ⟨a,ua⟩ := mem_filter.mp hA
    apply mem_filter.mpr
    refine ⟨left_mem_involutionBlocks a s,mem_map.mpr ⟨u,ua,?_⟩⟩
    change v*u⁻¹*u=v
    simp
  · exact (map_injective e).injOn

theorem involution_degree_count (k : ℕ) (x : G) :
    Fintype.card G * pointLoad (involutionBlocks G k) x =
      (involutionBlocks G k).card*k := by
  let T := involutionBlocks G k
  have h := point_load_total T (k:=k) fun _ hB => involutionBlocks_uniform hB
  have each (y : G) (_ : y∈(univ : Finset G)) : pointLoad T y = pointLoad T x :=
    involution_degree_eq k y x
  rw [sum_congr rfl each,sum_const,nsmul_eq_mul,Nat.cast_id,card_univ] at h
  exact h.trans (Nat.mul_comm ..)

theorem involution_power_caps (m : ℕ) (x : G) :
    (involutionBlocks G (2*m)).card ≤ (Fintype.card G)^(m+1) ∧
    pointLoad (involutionBlocks G (2*m)) x ≤ (2*m)*(Fintype.card G)^m := by
  let v := Fintype.card G
  have flags := (involution_union_counts (G:=G) m).1
  have card : (involutionBlocks G (2*m)).card ≤ v^(m+1) := by
    calc
      _ ≤ _ := flags
      _ ≤ v*v^m := Nat.mul_le_mul (involutions G).card_le_univ
        ((Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left (Nat.div_le_self v 2) _))
      _ = _ := (pow_succ' v m).symm
  refine ⟨card,?_⟩
  have pos : 0<v := Fintype.card_pos
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    v*pointLoad (involutionBlocks G (2*m)) x = _ := involution_degree_count (2*m) x
    _ ≤ v^(m+1)*(2*m) := Nat.mul_le_mul_right _ card
    _ = _ := by rw [pow_succ'];ring

#print axioms involution_power_caps

#print axioms involutionBlocks_uniform
#print axioms left_mem_involutionBlocks
#print axioms involution_degree_eq
#print axioms involution_degree_count
end
end Erdos722.RegularPoisson
