import Erdos478WeightedBoxInformation

/-! # Entropy of an arbitrary finite law from the three-observable box estimate -/
namespace Erdos478.WeightedInformation.Law
open Real
noncomputable section
variable {X Y : Type*} [DecidableEq Y] (P : Law X) (f g h : X → Y)

theorem mean_sub (a b : X → ℝ) :
    P.mean (fun x => a x-b x)=P.mean a-P.mean b := by
  simp [mean,mul_sub,Finset.sum_sub_distrib]

theorem information_with_ratio (box : P.BoxBound f g h) {r : ℝ} (hr : 0<r) (hr' : r<1) :
    6*P.sourceEntropy≤log 1331+11+3*P.entropy f+4*P.entropy g+4*P.entropy h -
      18*log (1-r)+18*(-log r)*P.sourceEntropy := by
  have e := P.entropy_coding (P.labelOf f g h) hr hr'
  simp only [mean_sub,mean_const,mean_smul] at e
  have s := mul_le_mul_of_nonneg_left (P.mean_label f g h) (neg_nonneg.mpr (log_nonpos hr.le hr'.le))
  linarith only [e,s,P.mean_log_cell f g h box]

theorem information_from_boxes (box : P.BoxBound f g h) :
    6*P.sourceEntropy≤3*P.entropy f+4*P.entropy g+4*P.entropy h+
      log 1331+29+18*log (2+P.sourceEntropy) := by
  let d := P.sourceEntropy
  have hd : 0≤d := P.source_nonneg
  have ha : 0<1+d := by linarith
  have hb : 0<2+d := by linarith
  let r := (1+d)/(2+d)
  have hr : 0<r := div_pos ha hb
  have hr' : r<1 := (div_lt_one hb).mpr (by linarith)
  have hq : 1-r=(2+d)⁻¹ := by dsimp [r];field_simp;ring
  have hi : r⁻¹=(2+d)/(1+d) := by simp [r]
  have small := log_le_sub_one_of_pos (inv_pos.mpr hr)
  rw [log_inv,hi] at small
  have ratio : (2+d)/(1+d)-1=1/(1+d) := by field_simp;ring
  rw [ratio] at small
  have cost := mul_le_mul_of_nonneg_right small hd
  have cap : 1/(1+d)*d≤1 := by rw [div_mul_eq_mul_div,one_mul];exact (div_le_one ha).mpr (by linarith)
  have e := P.information_with_ratio f g h box hr hr'
  rw [hq,log_inv] at e
  change 6*d≤_ at e ⊢
  change 6*d≤_+18*(-log r)*d at e
  change 6*d≤_+18*log (2+d)
  linarith only [e,cost.trans cap]

#print axioms information_from_boxes
end
end Erdos478.WeightedInformation.Law
