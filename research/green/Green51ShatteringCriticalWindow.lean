import Green51AffineProjectionRank
import Green51DownwardCriticalDimension

/-! # Critical codimensions and unrestricted projections -/

open Finset Green53ParityThreshold Green51DownwardDiameter
open scoped Classical Pointwise FinsetFamily symmDiff
namespace Green51Shattering

open Green51MiddleMass Filter Real
open scoped Topology

/-- The same threshold describes the largest surjective coordinate projection for arbitrary doubles. -/
theorem projection_density_iff (n s : ℕ) (α : ℝ) :
    (∃ A : Finset (Fin n → F), α ≤ (A.dens:ℝ) ∧ (supports (A+A)).vcDim ≤ s) ↔
    α ≤ (capacity n s:ℝ)/2^n := by
  constructor
  · rintro ⟨A,mass,dim⟩
    have cap := vc_capacity A dim
    have density : (A.dens:ℝ) = (A.card:ℝ)/2^n := by
      rw [nnratCast_dens]; simp [F,Fintype.card_pi]
    rw [density] at mass
    exact mass.trans (div_le_div_of_nonneg_right (by exact_mod_cast cap) (by positivity))
  · intro h
    obtain ⟨A,mass,down,small⟩ := (density_iff n s α).mpr h
    exact ⟨A,mass,by rwa [← extremal_dimension _ (extremal_of_downward down)]⟩

/-- Every attainable downward minimum is also the minimum among shattering-extremal doubles. -/
theorem least_extremal {n k : ℕ} {α : ℝ} (best : IsLeast (dimensions n α) k) :
    IsLeast {j | ∃ A : Finset (Fin n → F), Extremal (A+A) ∧ α ≤ (A.dens:ℝ) ∧
      maxCosetDim F (Fin n → F) (↑(A+A) : Set (Fin n → F)) = j} k := by
  obtain ⟨A,down,mass,dim⟩ := best.1
  refine ⟨⟨A,extremal_of_downward down,mass,dim⟩, ?_⟩
  rintro j ⟨C,ext,dens,rfl⟩
  obtain ⟨B,m,hd,le⟩ := downward_witness C ext
  exact (best.2 ⟨B,hd,dens.trans m,rfl⟩).trans le

theorem extremal_critical {c : ℝ} (pos : 0 < c) (b : ℕ) :
    (∀ᶠ n : ℕ in atTop, ∀ A : Finset (Fin n → F), Extremal (A+A) →
      1/2-c/√(n:ℝ) < (A.dens:ℝ) →
      n ≤ maxCosetDim F (Fin n → F) (↑(A+A) : Set (Fin n → F)) + b) ↔
    ⌊c*√(2*π)⌋₊+1 ≤ b := by
  rw [← critical_iff pos b]
  constructor
  · intro h
    filter_upwards [h] with n law
    exact fun A down => law A (extremal_of_downward down)
  · intro h
    filter_upwards [h] with n law
    intro A ext mass
    obtain ⟨B,m,hd,le⟩ := downward_witness A ext
    exact (law B hd (mass.trans_le m)).trans (Nat.add_le_add_right le b)

end Green51Shattering

#print axioms Green51Shattering.projection_density_iff
#print axioms Green51Shattering.least_extremal
#print axioms Green51Shattering.extremal_critical
