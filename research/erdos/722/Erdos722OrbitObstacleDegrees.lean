import Erdos722ProtectedImageLoads
import Erdos722PartialDesignLinkCounts
import Erdos722RankedPartialDesignPairs

/-! Source degrees for partial Steiner systems and target degrees for any
regularly invariant forbidden family. -/
namespace Erdos722.ResilientOrbits
open Finset Equiv HigherRegularPacking
open scoped Classical
noncomputable section
variable {X G : Type*} [Fintype X] [DecidableEq X] [Group G] [Fintype G]

def invariantUnderRight (F : Finset (Finset G)) : Prop :=
  ∀ g : G,∀ A∈F,A.map (Equiv.mulRight g).toEmbedding∈F

omit [Fintype G] in
theorem degree_constant {F : Finset (Finset G)} (stable : invariantUnderRight F) (x y : G) :
    degreeAt F x=degreeAt F y := by
  have bound (a b : G) : degreeAt F a≤degreeAt F b := by
    let g := a⁻¹*b
    let e := Equiv.mulRight g
    have eq : e a=b := by simp [e,g]
    apply card_le_card_of_injOn (fun A => A.map e.toEmbedding)
    · intro A hA
      obtain ⟨mem,ha⟩ := mem_filter.mp hA
      exact mem_filter.mpr ⟨stable g A mem,mem_map.mpr ⟨a,ha,eq⟩⟩
    · exact (map_injective e.toEmbedding).injOn
  exact le_antisymm (bound x y) (bound y x)

theorem degree_sum (F : Finset (Finset X)) {k : ℕ} (sizes : ∀ A∈F,A.card=k) :
    ∑ x : X,degreeAt F x=F.card*k := by
  have byPoint (x : X) : degreeAt F x=∑ A∈F,if x∈A then 1 else 0 := by
    rw [←sum_filter]
    simp [degreeAt]
  simp_rw [byPoint]
  rw [sum_comm]
  calc
    _=∑ A∈F,k := sum_congr rfl fun A hA => by rw [←sum_filter];simpa using sizes A hA
    _=_ := by simp

theorem regular_degree {F : Finset (Finset G)} {k : ℕ} (sizes : ∀ A∈F,A.card=k)
    (stable : invariantUnderRight F) (x : G) :
    Fintype.card G*degreeAt F x=F.card*k := by
  classical
  have h := degree_sum F sizes
  simpa only [fun y => degree_constant stable y x,sum_const,card_univ,smul_eq_mul] using h

theorem partial_degrees {D : Finset (Finset X)} {r k : ℕ} (rk : r≤k) (hr : 1≤r)
    (u : ∀ A∈D,A.card=k) (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r) :
    D.card≤(Fintype.card X)^r ∧ ∀ x,degreeAt D x≤(Fintype.card X)^(r-1) := by
  have drop {a b c : ℕ} (bp : 0<b) (h : a*b≤c) : a≤c :=
    (Nat.le_mul_of_pos_right _ bp).trans h
  refine ⟨(drop (Nat.choose_pos rk) (partial_block_count D u thin)).trans (Nat.choose_le_pow ..),?_⟩
  intro x
  have h := star_rank_count D u thin {x} (card_singleton x) hr
  have bound := drop (Nat.choose_pos (Nat.sub_le_sub_right rk 1)) h
  have eq : HigherRegularPacking.star D {x}=D.filter (fun A => x∈A) := by ext; simp [HigherRegularPacking.star]
  rw [eq] at bound
  exact bound.trans ((Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _))

#print axioms degree_constant
#print axioms degree_sum
#print axioms regular_degree
#print axioms partial_degrees
end
end Erdos722.ResilientOrbits
