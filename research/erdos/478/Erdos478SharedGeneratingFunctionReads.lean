import Erdos478EmpiricalOccupancyTransforms
import Erdos478CommonLogarithmicMasks

/-! Each virtual rate uses the same Bernoulli sample. A finite grid of
generating function values therefore costs no extra factorial reads. -/
namespace Erdos478.MultiplicitySamples
open Finset BinomialReadout SampledRepeats ThinnedImages
open scoped Classical
variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem node_error (V : Finset α) (Y : Finset β) (f : α → β) (covers : V.image f⊆Y) {m k : ℕ}
    (mp : 0<m) (fit : 2*m≤k) {s : ℝ} (floorRate : rate k m≤s) (small : s≤1/4)
    {z : ℝ} (zp : 0≤z) (zh : z≤1/2) :
    chance V s (fun J ↦ V.card*tolerance m≤|readTransform Y f (s/(1-z)) k J-populationTransform V Y f z|)≤
      2*Real.exp (-(V.card:ℝ)/(threshold k)) := by
  let r := s/(1-z)
  let δ := (1/2:ℝ)^m
  have sp := (rate_range mp fit).1.trans_le floorRate
  have tp : 0<1-z := by linarith
  have rt : (1-z)*r=s := by dsimp [r];field_simp
  have sr : s≤r := by dsimp [r];rw [le_div_iff₀ tp];nlinarith [mul_nonneg sp.le zp]
  have rp : 0<r := sp.trans_le sr
  have rh : r≤1/2 := by dsimp [r];rw [div_le_iff₀ tp];linarith
  have ru : r≤1 := by linarith
  have atten := (pow_le_pow_left₀ (sub_nonneg.mpr ru) (sub_le_sub_left (floorRate.trans sr) 1) (k+1)).trans (schedule_bias mp fit)
  have raw := transform_bias V Y f covers tp.le (by linarith : 1-z≤1) rp ru k
  rw [rt,sub_sub_cancel] at raw
  have bias := raw.trans (mul_le_mul_of_nonneg_right atten (Nat.cast_nonneg V.card))
  let g := readTransform Y f r k
  have step : boundedSteps V g (2*3^k) := by
    intro J hj i hi hn
    change |((Y.card:ℝ)-estimate r k f (insert i J))-((Y.card:ℝ)-estimate r k f J)|≤_
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact estimate_steps V rp rh k f J hj i hi hn
  have c1 : (1:ℝ)≤2*3^k := by have h := one_le_pow₀ (by norm_num : (1:ℝ)≤3) (n:=k);linarith
  have su : s≤1 := by linarith
  have tail := absolute_tail V sp.le su c1 (by positivity : 0≤δ)
    (pow_le_one₀ (by norm_num : (0:ℝ)≤1/2) (by norm_num)) g step
  apply (chance_mono V sp.le su ?_).trans (tail.trans ?_)
  · intro J _ hj
    have tri := abs_sub_le (g J) (weighted V s g) (populationTransform V Y f z)
    change V.card*(2*δ)≤|g J-populationTransform V Y f z| at hj
    change |weighted V s g-populationTransform V Y f z|≤δ*V.card at bias
    linarith
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
  have bk := noise_budget (show 0<k by omega) (show m≤k by omega)
  have den : 0<(threshold k:ℝ) := by unfold threshold;positivity
  have eq : δ^2*(4:ℝ)^m=1 := by
    dsimp [δ];rw [←pow_mul,pow_mul',←mul_pow];norm_num
  have e : 4*(2*3^k:ℝ)^2≤δ^2*(threshold k) := by
    calc
      _ = δ^2*(16*(3^k)^2*4^m) := by linear_combination -(16*(3^k)^2)*eq
      _ ≤ _ := mul_le_mul_of_nonneg_left bk (sq_nonneg δ)
  rw [div_le_div_iff₀ (by positivity) den]
  nlinarith [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg V.card)]

theorem grid_error (V : Finset α) (Y : Finset β) (f : α → β) (covers : V.image f⊆Y)
    (Z : Finset ℝ) (nodes : ∀ z∈Z,0≤z ∧ z≤1/2) {m k : ℕ} (mp : 0<m) (fit : 2*m≤k)
    {s : ℝ} (floorRate : rate k m≤s) (small : s≤1/4) :
    chance V s (fun J ↦ ∃ z∈Z,V.card*tolerance m≤|readTransform Y f (s/(1-z)) k J-populationTransform V Y f z|)≤
      Z.card*(2*Real.exp (-(V.card:ℝ)/(threshold k))) := by
  have sp := (rate_range mp fit).1.trans_le floorRate
  apply (finite_union V Z sp.le (by linarith) _).trans
  calc
    _ ≤ ∑ _z∈Z,2*Real.exp (-(V.card:ℝ)/(threshold k)) := sum_le_sum fun z hz ↦ node_error V Y f covers mp fit floorRate small (nodes z hz).1 (nodes z hz).2
    _ = _ := by simp

end Erdos478.MultiplicitySamples

#print axioms Erdos478.MultiplicitySamples.node_error
#print axioms Erdos478.MultiplicitySamples.grid_error
