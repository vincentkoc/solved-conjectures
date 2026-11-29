import Erdos478PredictionDensity
import Erdos478SelectedPrimeReciprocals

/-! # A log-log lower tail for errors in forecasting factorial collisions -/

namespace Erdos478.CollisionPatterns
open Finset Filter Topology Real BandWeights BinaryGap
open scoped Classical
noncomputable section

def eligible (J : ℕ) := lengths broad 3 J

theorem eligible_mem {J l : ℕ} : l∈eligible J ↔ l.Prime ∧ broad l ∧ 3<l ∧ l≤J := by
  simp [eligible,lengths,mem_Ioc,and_assoc,and_comm,and_left_comm]

theorem forecast_exponential (J t : ℕ) (P : Forecast) {z : ℝ} (hz : 0<z) (hz' : z≤1) :
    missLaw J (eligible J) P t≤exp (-(1-z)*harmonicMass broad J-(t:ℝ)*log z) := by
  have bound := forecast_tail P t (s:=eligible J) (J:=J) (fun _ hi => eligible_mem.mp hi) hz hz'
  apply bound.trans
  have e : z^t=exp ((t:ℝ)*log z) := by rw [exp_nat_mul,exp_log hz]
  rw [e,exp_sub]
  apply div_le_div_of_nonneg_right _ (exp_pos _).le
  have eq : -(1-z)*harmonicMass broad J=∑ l∈eligible J, -((1-z)/(l:ℝ)) := by
    simp only [harmonicMass,eligible,mul_sum,div_eq_mul_inv,neg_mul]
  rw [eq,exp_sum]
  apply Finset.prod_le_prod
  · intro l hl
    have size : (1:ℝ)≤l := by exact_mod_cast (eligible_mem.mp hl).1.one_le
    exact sub_nonneg.mpr ((div_le_one (by linarith : 0<(l:ℝ))).mpr (by linarith))
  · intro l _
    linarith only [Real.add_one_le_exp (-((1-z)/(l:ℝ)))]

theorem logarithmic_rate (input : countingInput broad (1/3)) {b z A : ℝ} (hb : 0≤b)
    (hz : 0<z) (hz' : z≤1) (hA : A<(1-z)/3+b*log z) :
    ∀ᶠ J : ℕ in atTop, ∀ P : Forecast,
      missLaw J (eligible J) P ⌊b*log (log J)⌋₊<exp (-A*log (log J)) := by
  have M := reciprocal_limit (by norm_num : (0:ℝ)<1/3) input
  have rate := (M.const_mul (1-z)).add_const (b*log z)
  rw [show (1-z)*(1/3 : ℝ)+b*log z=(1-z)/3+b*log z by ring] at rate
  filter_upwards [rate.eventually_const_lt hA,loglog_grows.eventually_gt_atTop 0] with J hJ L
  intro P
  apply (forecast_exponential J _ P hz hz').trans_lt
  apply exp_lt_exp.mpr
  have fc := mul_le_mul_of_nonpos_right (Nat.floor_le (mul_nonneg hb L.le)) (log_nonpos hz.le hz')
  change A<(1-z)*(harmonicMass broad J/log (log J))+b*log z at hJ
  have eq : ((1-z)*(harmonicMass broad J/log (log J))+b*log z)*log (log J)=
      (1-z)*harmonicMass broad J+(b*log (log J))*log z := by field_simp
  have gain := mul_lt_mul_of_pos_right hJ L
  rw [eq] at gain
  linarith only [gain,fc]

#print axioms eligible_mem
#print axioms forecast_exponential
#print axioms logarithmic_rate
end
end Erdos478.CollisionPatterns
