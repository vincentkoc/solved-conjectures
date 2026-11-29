import Green51BalancedPairRounding
import Green51PairedMultiplicitySteps

/-! # The population means and rounding error of the sampled representation counts -/

open scoped Pointwise

open Finset Green50Downsets Green51ColouredSubbases Green51PopularLayers
namespace Green51PartitionConcentration

theorem quota_pair_mass {n L : ℕ} (A : Finset (Cube n)) (hl : 0 < L) (fits : L ≤ A.card)
    (i : Fin L) (z : Cube n) :
    ((balanced_quota A.card L i:ℝ)/A.card)^2*(representatives A z).card ≤ 4*(2:ℝ)^n/(L:ℝ)^2 := by
  have kp : 0 < (A.card:ℝ) := by exact_mod_cast hl.trans_le fits
  have lp : 0 < (L:ℝ) := by exact_mod_cast hl
  have upper := Nat.mul_le_mul_left L (quota_ceiling A.card L i)
  rw [Nat.mul_add,Nat.mul_one] at upper
  have room := Nat.mul_div_le A.card L
  have bound : L*balanced_quota A.card L i ≤ 2*A.card := by omega
  have q : (balanced_quota A.card L i:ℝ)/A.card ≤ 2/(L:ℝ) := by
    apply (div_le_div_iff₀ kp lp).mpr
    simpa [mul_comm] using (show (L:ℝ)*(balanced_quota A.card L i:ℝ) ≤ 2*(A.card:ℝ) by exact_mod_cast bound)
  have card : (representatives A z).card ≤ 2^n := by
    apply (card_filter_le ..).trans
    simpa [Cube] using card_le_univ A
  calc _ ≤ (2/(L:ℝ))^2*(2:ℝ)^n := by gcongr <;> exact_mod_cast card
       _ = _ := by rw [div_pow];ring

theorem large_rescaled_deviation {a r p L u err : ℝ} (lp : 0 < L)
    (rounding : |L^2*p^2*r-r| ≤ err) (bad : err+2*L^2*u ≤ |L^2*a-r|) :
    2*u ≤ |a-p^2*r| := by
  have split : L^2*a-r=L^2*(a-p^2*r)+(L^2*p^2*r-r) := by ring
  rw [split] at bad
  have le := bad.trans (abs_add_le _ _)
  rw [abs_mul,abs_of_nonneg (sq_nonneg L)] at le
  have bound : (2*u)*L^2 ≤ |a-p^2*r| * L^2 := by linarith
  exact (mul_le_mul_iff_left₀ (sq_pos_of_pos lp)).mp bound

end Green51PartitionConcentration

#print axioms Green51PartitionConcentration.quota_pair_mass
#print axioms Green51PartitionConcentration.large_rescaled_deviation
