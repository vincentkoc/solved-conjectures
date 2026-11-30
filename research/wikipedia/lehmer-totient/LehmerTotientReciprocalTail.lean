import LehmerTotientRatioMean

/-! # A dyadic tail estimate for reciprocal totients -/

open Finset Real
namespace LehmerTotient.WitnessCounts

private theorem dyadic_block {Y : ℕ} (yp : 0 < Y) :
    ∑ d ∈ Ico Y (2*Y), 1/((d:ℝ)*d.totient) ≤ 2*exp 1/Y := by
  have yr : (0:ℝ) < Y := by exact_mod_cast yp
  have block : Ico Y (2*Y) ⊆ Ioc 0 (2*Y) := by
    intro d hd
    obtain ⟨lo,hi⟩ := mem_Ico.mp hd
    exact mem_Ioc.mpr ⟨yp.trans_le lo,hi.le⟩
  have each {d : ℕ} (hd : d ∈ Ico Y (2*Y)) :
      (1:ℝ)/(d*d.totient) ≤ ((d:ℝ)/d.totient)/(Y:ℝ)^2 := by
    have le := (mem_Ico.mp hd).1
    have dr : (0:ℝ) < d := by exact_mod_cast yp.trans_le le
    have tp : (0:ℝ) < d.totient := by exact_mod_cast Nat.totient_pos.mpr (yp.trans_le le)
    calc
      _ = ((d:ℝ)/d.totient)/(d:ℝ)^2 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ yr.le (by exact_mod_cast le) 2)
  have pre := (sum_le_sum (fun d hd ↦ each hd)).trans_eq (sum_div ..).symm
  have mono : ∑ d ∈ Ico Y (2*Y),(d:ℝ)/d.totient ≤ ∑ d ∈ Ioc 0 (2*Y),(d:ℝ)/d.totient :=
    sum_le_sum_of_subset_of_nonneg block (fun _ _ _ ↦ by positivity)
  calc
    _ ≤ _ := pre
    _ ≤ _ := div_le_div_of_nonneg_right (mono.trans (totient_ratio_mean (2*Y))) (by positivity)
    _ = _ := by push_cast;field_simp

theorem reciprocal_tail {Y Z : ℕ} (yp : 0 < Y) :
    ∑ d ∈ Icc Y Z,1/((d:ℝ)*d.totient) ≤ 4*exp 1/Y := by
  have dyad (j : ℕ) : ∀ Y : ℕ, 0 < Y →
      ∑ d ∈ Ico Y (2^j*Y),1/((d:ℝ)*d.totient) ≤ 4*exp 1/Y := by
    induction j with
    | zero =>
      intro Y _
      simp only [pow_zero,one_mul,Ico_self,sum_empty];positivity
    | succ j ih =>
      intro Y yp
      have pos : 0 < 2*Y := by omega
      have lo : Y ≤ 2*Y := by omega
      have hi : 2*Y ≤ 2^j*(2*Y) :=
        le_mul_of_one_le_left (by omega) (Nat.one_le_pow _ _ (by decide))
      rw [pow_succ,Nat.mul_assoc,←sum_Ico_consecutive _ lo hi]
      have h := add_le_add (dyadic_block yp) (ih (2*Y) pos)
      apply h.trans_eq
      have yr : (Y:ℝ) ≠ 0 := by exact_mod_cast yp.ne'
      push_cast
      field_simp
      ring
  have zp : Z < 2^(Z+1)*Y := by
    have big : Z < 2^(Z+1) := lt_trans (show Z < Z+1 by omega) (Nat.lt_two_pow_self (n:=Z+1))
    exact big.trans_le (le_mul_of_one_le_right (by positivity) yp)
  exact (sum_le_sum_of_subset_of_nonneg
    (show Icc Y Z ⊆ Ico Y (2^(Z+1)*Y) from fun d h ↦
      mem_Ico.mpr ⟨(mem_Icc.mp h).1,(mem_Icc.mp h).2.trans_lt zp⟩)
    (fun _ _ _ ↦ by positivity)).trans (dyad (Z+1) Y yp)

end LehmerTotient.WitnessCounts

#print axioms LehmerTotient.WitnessCounts.reciprocal_tail
