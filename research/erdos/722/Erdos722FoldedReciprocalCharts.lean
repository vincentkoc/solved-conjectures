import Erdos722PuncturedQuadruplePartition

/-! Reciprocal charts with a common finite point set for all indices. -/

namespace Erdos722.FoldedSystems
open OnePoint Finset HoleGeometry
variable {K : Type*} [Field K]

/-- Reciprocal coordinates with the field convention that the inverse of zero is zero. -/
def reciprocal (t : K) : K ≃ K where
  toFun x := (x - t)⁻¹
  invFun y := y⁻¹ + t
  left_inv x := by simp
  right_inv y := by simp

/-- All indices use the same point set, including the point at the pole of a finite chart. -/
def coordinates : OnePoint K → K ≃ K
  | ∞ => Equiv.refl K
  | (t : K) => reciprocal t

noncomputable def row [Fintype K] (t : OnePoint K) := affineFamily (coordinates t)

def finiteLabel : K ↪ OnePoint K := ⟨OnePoint.some, OnePoint.coe_injective⟩

variable [Fintype K]

theorem mem_row (t : OnePoint K) (B : Finset K) :
    B ∈ row t ↔ B.card = 4 ∧ ∑ x ∈ B, coordinates t x = 0 := mem_affineFamily _ _

theorem row_design [CharP K 2] (t : OnePoint K) : (row t).IsBlockDesign 3 4 :=
  affine_isBlockDesign _

omit [Field K] [Fintype K] in
theorem mem_finiteLabel (B : Finset K) (t : K) :
    (↑t : OnePoint K) ∈ B.map finiteLabel ↔ t ∈ B :=
  mem_map' _

omit [Field K] [Fintype K] in
theorem infinite_outside (B : Finset K) : (∞ : OnePoint K) ∉ B.map finiteLabel := by
  rintro h
  obtain ⟨x, _, hx⟩ := mem_map.mp h
  exact coe_ne_infty x hx

variable [DecidableEq K] [CharP K 2]

/-- Away from its pole a folded chart agrees with the projective puncture. -/
theorem external_chart (B : Finset K) (t : OnePoint K) (ht : t ∉ B.map finiteLabel) :
    centered t (B.map finiteLabel) ↔ B ∈ row t := by
  rw [mem_row]
  cases t with
  | infty =>
    rw [centered_infty, flat, and_iff_right ht, card_map, sum_map]
    rfl
  | coe t =>
    rw [centered_in_chart (reciprocalChart t) (chart_pole t), flat]
    have hout : ∞ ∉ move (reciprocalChart t) (B.map finiteLabel) := by
      rwa [← chart_pole t, mem_move]
    rw [and_iff_right hout, move, card_map, card_map, sum_map, sum_map]
    have hsum (x : K) (hx : x ∈ B) :
        coord (reciprocalChart t • (↑x : OnePoint K)) = coordinates (↑t) x := by
      have ha : x ≠ t := fun he ↦ ht ((mem_finiteLabel B t).mpr (he ▸ hx))
      rw [chart_finite ha]
      exact one_div _
    rw [← sum_congr rfl hsum]
    rfl

/-- Every quartet has exactly one label outside the quartet itself. -/
theorem unique_external (B : Finset K) (hB : B.card = 4) :
    ∃! t : OnePoint K, t ∉ B.map finiteLabel ∧ B ∈ row t := by
  obtain ⟨t, ht, hu⟩ := projective_partition.1 (B.map finiteLabel) (by simpa using hB)
  have ho := center_omitted ht
  refine ⟨t, ⟨ho, (external_chart B t ho).mp ht⟩, ?_⟩
  rintro u ⟨ho', hm⟩
  exact hu u ((external_chart B u ho').mpr hm)

#print axioms row_design
#print axioms external_chart
#print axioms unique_external
end Erdos722.FoldedSystems
