import ThetaHardyFullCharge

/-! Finite sample second moments for both full signed label statistics, including the axis. -/
noncomputable section
open Finset
namespace Arxiv.«2501.03234».ThetaHardyChargeMoments
open ThetaHardyLabelMoment ThetaHardyFullCharge

lemma offset {a b : ℝ} (hb : |a|≤b) (f : ℕ → ℝ) (X : ℕ) :
    (∑ n∈range X,(a+f n)^2)≤2*X*b^2+2*∑ n∈range X,(f n)^2 := by
  have sq : a^2≤b^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hb 2
  have e (n : ℕ) : (a+f n)^2≤2*b^2+2*(f n)^2 := by nlinarith [sq_nonneg (a-f n)]
  apply (sum_le_sum (s:=range X) (fun n _ => e n)).trans_eq
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,←mul_sum]
  ring

theorem counts : ∃ C : ℝ,0≤C ∧ ∀ H X : ℕ,
    (∑ n∈range X,(countCharge n H)^2)≤C*((X:ℝ)+H^2)*H^2 := by
  obtain ⟨C,hC,v⟩ := ThetaHardyCountVariance.finite
  refine ⟨2*C+6,by positivity,?_⟩
  intro H X
  simp_rw [count_eq]
  have e := (offset (axis_count H) (unweighted H H) X).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (v H H X) (by norm_num : (0:ℝ)≤2)) _)
  apply e.trans
  nlinarith only [mul_nonneg hC (sq_nonneg ((H:ℝ)^2)),mul_nonneg (Nat.cast_nonneg (α:=ℝ) X) (sq_nonneg (H:ℝ)),sq_nonneg ((H:ℝ)^2)]

theorem masses : ∃ C : ℝ,0≤C ∧ ∀ H X : ℕ,
    (∑ n∈range X,(massCharge n H)^2)≤C*X+(2*X+4*(H:ℝ)^2)*(harmonic H:ℝ)^2 := by
  obtain ⟨C,hC,v⟩ := ThetaHardyMassVariance.finite
  refine ⟨2*C,by positivity,?_⟩
  intro H X
  simp_rw [mass_eq]
  have e := (offset (axis_mass H) (weighted H H) X).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (v H H X) (by norm_num : (0:ℝ)≤2)) _)
  apply e.trans_eq
  ring

end Arxiv.«2501.03234».ThetaHardyChargeMoments
#print axioms Arxiv.«2501.03234».ThetaHardyChargeMoments.counts
#print axioms Arxiv.«2501.03234».ThetaHardyChargeMoments.masses
