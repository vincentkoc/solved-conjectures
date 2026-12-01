import Erdos478SmoothedPopulationBias
import Erdos478SmoothedScoreInfluence
import Erdos478MaskObservationSchedules

/-! Take k smoothing trials and sample with rate m/k. A population of
exponential size in k controls the variance while the bias decays in m. -/
namespace Erdos478.BinomialReadout
open Finset SampledRepeats
open scoped Classical
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

noncomputable def rate (k m : ℕ) : ℝ := (m:ℝ)/k
def threshold (k : ℕ) := 1024^k

theorem rate_range {m k : ℕ} (pos : 0<m) (fit : 2*m≤k) : 0<rate k m ∧ rate k m≤1/2 := by
  have kp : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have hp : 2*(m:ℝ)≤k := by exact_mod_cast fit
  exact ⟨div_pos (by exact_mod_cast pos) kp,(div_le_iff₀ kp).mpr (by linarith)⟩

theorem schedule_bias {m k : ℕ} (pos : 0<m) (fit : 2*m≤k) : (1-rate k m)^(k+1)≤(1/2:ℝ)^m := by
  have ⟨sp,sh⟩ := rate_range pos fit
  have lo : 0≤1-rate k m := by linarith
  have kp : (k:ℝ)≠0 := by exact_mod_cast (show k≠0 by omega)
  have product : (k:ℝ)*(-rate k m)=m*(-1:ℝ) := by unfold rate;field_simp
  have small : Real.exp (-1)≤1/2 := by
    rw [Real.exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp (1:ℝ)])
  calc
    _ ≤ (1-rate k m)^k := by rw [pow_succ];exact mul_le_of_le_one_right (pow_nonneg lo _) (by linarith)
    _ ≤ (Real.exp (-rate k m))^k := pow_le_pow_left₀ lo (Real.one_sub_le_exp_neg _) _
    _ = (Real.exp (-1))^m := by rw [←Real.exp_nat_mul,product,Real.exp_nat_mul]
    _ ≤ _ := pow_le_pow_left₀ (Real.exp_pos _).le small _

theorem noise_budget {m k : ℕ} (kp : 0<k) (mk : m≤k) :
    (16:ℝ)*(3^k)^2*4^m≤threshold k := by
  have h : (16:ℝ)≤16^k := by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ)≤16) kp
  have h4 := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤4) mk
  calc
    _ ≤ 16^k*(3^k)^2*4^k := by gcongr
    _ = ((16*9*4:ℝ)^k) := by simp only [mul_pow,show (9:ℝ)=3^2 by norm_num,←pow_mul,Nat.mul_comm]
    _ ≤ _ := by unfold threshold;push_cast;exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem single_error (V : Finset α) (f : α → β) {m k : ℕ} (pos : 0<m) (fit : 2*m≤k)
    {s : ℝ} (floorRate : rate k m≤s) (sh : s≤1/2) :
    ThinnedImages.chance V s (fun J ↦ V.card*ThinnedImages.tolerance m≤
      |estimate s k f J-(V.image f).card|)≤2*Real.exp (-(V.card:ℝ)/(threshold k)) := by
  let δ := (1/2:ℝ)^m
  let g := estimate s k f
  have sp := (rate_range pos fit).1.trans_le floorRate
  have su : s≤1 := by linarith
  have atten := (pow_le_pow_left₀ (sub_nonneg.mpr su) (sub_le_sub_left floorRate 1) (k+1)).trans (schedule_bias pos fit)
  have bound := (population_bias V f sp su k).trans (mul_le_mul_of_nonneg_right atten (Nat.cast_nonneg _))
  have c1 : (1:ℝ)≤2*3^k := by have h := one_le_pow₀ (by norm_num : (1:ℝ)≤3) (n:=k);linarith
  have tail := ThinnedImages.absolute_tail V sp.le su c1 (by positivity : 0≤δ)
    (pow_le_one₀ (by norm_num : (0:ℝ)≤1/2) (by norm_num)) g (estimate_steps V sp sh k f)
  apply (ThinnedImages.chance_mono V sp.le su ?_).trans (tail.trans ?_)
  · intro J _ hj
    have tri := abs_sub_le (g J) (weighted V s g) ((V.image f).card:ℝ)
    change V.card*(2*δ)≤|g J-(V.image f).card| at hj
    change |weighted V s g-(V.image f).card|≤δ*V.card at bound
    linarith
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
  have bk := noise_budget (show 0<k by omega) (show m≤k by omega)
  have den : 0<(threshold k:ℝ) := by unfold threshold;positivity
  have eq : δ^2*(4:ℝ)^m=1 := by
    dsimp [δ]
    rw [←pow_mul,pow_mul',←mul_pow]
    norm_num
  have e : 4*(2*3^k:ℝ)^2≤δ^2*(threshold k) := by
    have le := mul_le_mul_of_nonneg_left bk (sq_nonneg δ)
    calc
      _ = δ^2*(16*(3^k)^2*4^m) := by linear_combination -(16*(3^k)^2)*eq
      _ ≤ _ := le
  rw [div_le_div_iff₀ (by positivity) den]
  nlinarith [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg V.card)]

end Erdos478.BinomialReadout

#print axioms Erdos478.BinomialReadout.rate
#print axioms Erdos478.BinomialReadout.threshold
#print axioms Erdos478.BinomialReadout.rate_range
#print axioms Erdos478.BinomialReadout.schedule_bias
#print axioms Erdos478.BinomialReadout.noise_budget
#print axioms Erdos478.BinomialReadout.single_error
