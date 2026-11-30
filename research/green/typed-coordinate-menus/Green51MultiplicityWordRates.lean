import Green51WordProbabilityFactors
import Green51FinitePoissonCost
import Green51TypeSubexponentialCosts

/-! # Scaling integral profiles and the exact one-coordinate probability -/

open scoped Pointwise

open Finset Real Filter Green51OccupancyTypes
namespace Green51TypedCoordinateMenus
open scoped Classical Topology
variable {d : ℕ} (w : Fin (d+1) → ℕ)

def repeated (n : ℕ) (j : Fin (d+1)) := n*w j

theorem multiplicities_total (n : ℕ) : (∑ j,repeated w n j)=n*total_mass w := by simp [repeated,total_mass,mul_sum]

theorem multiplicities_weight (n : ℕ) (mean : (∑ j,w j*j.val)=total_mass w) :
    (∑ j,repeated w n j*j.val)=n*total_mass w := by
  simp only [repeated,Nat.mul_assoc,←mul_sum,mean]

theorem repeated_law {n : ℕ} (np : 0<n) (wp : 0<total_mass w) :
    proportions (repeated w n) (n*total_mass w)=proportions w (total_mass w) := by
  funext j
  by_cases h : j<d+1
  · simp only [proportions,extended_counts,dif_pos h,repeated,Nat.cast_mul]
    field_simp
  · simp only [proportions,extended_counts,dif_neg h,Nat.cast_zero,zero_div]

noncomputable def one_coordinate (n : ℕ) := draw_rate (repeated w n) (n*total_mass w)

noncomputable def shape_cost := poisson_cost (range (d+1)) (proportions w (total_mass w))

theorem exact_factors {n : ℕ} (np : 0<n) (wp : 0<total_mass w) :
    one_coordinate w n*exp ((n*total_mass w:ℕ)*shape_cost w)*(∏ j,scaled_hit (n*w j))=
      (scaled_hit (n*total_mass w))^2 := by
  have id := rate_prefactor (repeated w n) (Nat.mul_pos np wp) (multiplicities_total w n)
  rw [repeated_law w np wp] at id
  exact id

end Green51TypedCoordinateMenus

#print axioms Green51TypedCoordinateMenus.repeated
#print axioms Green51TypedCoordinateMenus.multiplicities_total
#print axioms Green51TypedCoordinateMenus.multiplicities_weight
#print axioms Green51TypedCoordinateMenus.repeated_law
#print axioms Green51TypedCoordinateMenus.one_coordinate
#print axioms Green51TypedCoordinateMenus.shape_cost
#print axioms Green51TypedCoordinateMenus.exact_factors
