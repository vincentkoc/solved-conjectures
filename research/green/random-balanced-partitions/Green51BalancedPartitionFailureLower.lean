import Green51CommonFlatFailureLower
import Green51BalancedSampleSizes

/-! # A probability obstruction for balanced partitions and any codimension budget -/

open scoped Pointwise

open Finset Real Green50Downsets Green51PopularBlockers Green51ColouredSubbases
open scoped Classical Pointwise
namespace Green51PartitionFailure

theorem balanced_lower {n b L t : ℕ} (hb : b<n) (A : Finset (Cube n)) (hk : 0<A.card)
    (C : Fin L → Finset A) (sz : ∀ i,(C i).card=balanced_quota A.card L i)
    (room : 2*(cost n b+1) ≤ L) :
    exp (-(2*(cost n b+1:ℝ))*((2:ℝ)^n/(L:ℝ)^2)) ≤ failure_fraction A C b t := by
  have lp : 0<L := by omega
  obtain ⟨i,eq'⟩ := floor_cell A.card L lp
  have cap : L*(C i).card ≤ A.card := by rw [sz,eq'];exact Nat.mul_div_le ..
  have fits : 2*((cost n b+1)*(C i).card) ≤ A.card := by
    rw [←Nat.mul_assoc];exact (Nat.mul_le_mul_right _ room).trans cap
  have lr : (0:ℝ)<L := by exact_mod_cast lp
  have kr : (0:ℝ)<A.card := by exact_mod_cast hk
  have c : ((C i).card:ℝ)*L ≤ A.card := by exact_mod_cast (show (C i).card*L≤A.card by simpa [mul_comm] using cap)
  have top : (A.card:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast (show A.card≤2^n by simpa [Cube] using card_le_univ A)
  have ratio : ((C i).card:ℝ)^2/A.card ≤ (2:ℝ)^n/(L:ℝ)^2 := by
    apply (div_le_div_iff₀ kr (by positivity)).mpr
    calc _ = (((C i).card:ℝ)*L)^2 := (mul_pow ..).symm
         _ ≤ (A.card:ℝ)^2 := pow_le_pow_left₀ (by positivity) c _
         _ ≤ _ := by rw [pow_two];exact mul_le_mul_of_nonneg_right top kr.le
  apply le_trans _ (failure_lower hb A hk C i t fits)
  apply exp_le_exp.mpr
  have scaled := mul_le_mul_of_nonneg_left ratio (show 0≤2*(cost n b+1:ℝ) by positivity)
  calc _ = -(2*(cost n b+1:ℝ)*((2:ℝ)^n/(L:ℝ)^2)) := by ring
       _ ≤ -(2*(cost n b+1:ℝ)*(((C i).card:ℝ)^2/A.card)) := neg_le_neg scaled
       _ = _ := by rw [div_eq_mul_inv,div_eq_mul_inv];ring

end Green51PartitionFailure

#print axioms Green51PartitionFailure.balanced_lower
