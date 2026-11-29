import Erdos722CriticalMeanRatio

/-! A uniform rate for the difference between the finite and limiting means. -/
namespace Erdos722.PoissonOverlap
open Finset
noncomputable section

private theorem ratio_gap {v b m n r a : ℝ} (vp : 0<v) (mp : 0<m) (mn : m≤n)
    (rp : 0≤r) (half : r≤1/2) (bp : 0≤b) (large : 2*b≤v)
    (loss : v*n≤v*m+b*n) (mean : a*m=r*n) :
    a≤1 ∧ v*|a-r|≤b := by
  have dbl : n≤2*m := by
    apply le_of_mul_le_mul_left (a:=v) _ vp
    nlinarith only [loss,mul_nonneg (sub_nonneg.mpr large) (mp.le.trans mn)]
  have upper : a≤2*r := by
    apply le_of_mul_le_mul_right (a:=m) _ mp
    nlinarith only [mean,mul_nonneg rp (sub_nonneg.mpr dbl)]
  have lower : r≤a := by
    apply le_of_mul_le_mul_right (a:=m) _ mp
    nlinarith only [mean,mul_nonneg rp (sub_nonneg.mpr mn)]
  refine ⟨by linarith, ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr lower)]
  apply le_of_mul_le_mul_right (a:=m) _ mp
  calc
    v*(a-r)*m = r*(v*n-v*m) := by linear_combination v*mean
    _ ≤ r*(b*n) := mul_le_mul_of_nonneg_left (by linarith only [loss]) rp
    _ = b*(a*m) := by rw [mean]; ring
    _ ≤ b*(1*m) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith only [upper,half]) mp.le) bp
    _ = b*m := by ring

theorem critical_mean_error {v t : ℕ} {D T : Finset (Finset (Fin v))}
    (d : D.IsBlockDesign t (2*t)) (e : T.IsBlockDesign t (2*t)) (ht : 0<t)
    (fits : 2*t≤v) (large : 2*t^2≤v) :
    overlapMean (2*t) D T≤1 ∧ (v:ℝ)*|overlapMean (2*t) D T-criticalRate t|≤(t:ℝ)^2 := by
  have rate := critical_rate_half ht
  apply ratio_gap (m:=((v-t).choose t:ℝ)) (n:=(v.choose t:ℝ))
  · exact_mod_cast (show 0<v by omega)
  · exact_mod_cast Nat.choose_pos (show t≤v-t by omega)
  · exact_mod_cast Nat.choose_le_choose t (Nat.sub_le v t)
  · exact rate.1.le
  · exact rate.2
  · positivity
  · exact_mod_cast large
  · exact_mod_cast separated_chooseBound ht fits
  · exact critical_mean_ratio d e fits

#print axioms critical_mean_error
end
end Erdos722.PoissonOverlap