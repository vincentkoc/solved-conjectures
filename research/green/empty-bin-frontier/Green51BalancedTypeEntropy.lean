import Green51BalancedPoissonTruncation

/-! # Entropy of an integer occupancy profile with balanced singleton and empty counts -/

open scoped Pointwise

open Finset Real Green51OccupancyTypes Green51TypedCoordinateMenus
namespace Green51EmptyBinFrontier
open scoped Topology
variable {k : ℕ}

noncomputable def atom_cost (j : ℕ) (x : ℝ) := x*log (x*(j.factorial:ℝ))

theorem normalized_cost (w : Fin (k+1) → ℕ) {W : ℕ} (wp : 0<W) (total : total_mass w=W) :
    shape_cost w=1+∑ j,atom_cost j.val ((w j:ℝ)/W) := by
  have pos : (0:ℝ)<W := by exact_mod_cast wp
  have h := empirical_cost w wp total
  unfold shape_cost
  rw [total]
  apply (mul_right_inj' pos.ne').mp
  rw [h,mul_add,mul_one,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i hi
  unfold atom_cost
  field_simp

theorem balanced_entropy (u : Fin k → ℕ) {W : ℕ} (wp : 0<W) (room : used u≤W) :
    shape_cost (balanced_counts u W)=1+
      (holes_units u:ℝ)/W*log ((holes_units u:ℝ)/W)+
      ((W-used u:ℕ):ℝ)/W*log (((W-used u:ℕ):ℝ)/W)+
      ∑ i,atom_cost (i.val+2) ((u i:ℝ)/W) := by
  rw [normalized_cost _ wp (balanced_total u room),Fin.sum_univ_succ,Fin.sum_univ_succ]
  simp only [hole_site,singleton_site,high_site,Fin.val_zero,Fin.val_succ]
  simp only [atom_cost,Nat.factorial_zero,Nat.factorial_one,Nat.cast_one,mul_one]
  ring

end Green51EmptyBinFrontier

#print axioms Green51EmptyBinFrontier.atom_cost
#print axioms Green51EmptyBinFrontier.normalized_cost
#print axioms Green51EmptyBinFrontier.balanced_entropy
