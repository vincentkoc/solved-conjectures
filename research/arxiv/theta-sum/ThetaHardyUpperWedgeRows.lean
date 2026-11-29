import ThetaHardyPrimitivePairMass
import ThetaHardyEndpointNumerators

/-! Removing all numerators below the denominator leaves a uniformly bounded signed Mellin row. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyUpperWedgeRows
open ThetaRowCorrelations ThetaUniformWindows ThetaHardyEndpointNumerators ThetaHardyPrimitivePairMass

def v (b u : ℕ) : ℝ := wave 1 b u
lemma wave_norm (b u : ℕ) : ‖v b u‖≤1 := by
  unfold v wave ThetaCotangentTriangle.reciprocalSign
  split_ifs <;> norm_num

lemma initial_bound {b : ℕ} (hb : 1<b) (n : ℕ) : ‖∑ i ∈ range n,v b (i+1)‖ ≤ 2*b := by
  have H := period_prefix (by omega : 0<b) (v b) (wave_norm b) (fun i => by simp [v,wave_period])
    (reflect_period (v b) (by simp [v,wave]) (fun t ht => by simp [v,wave_reflect hb 1 ht])) n
  simpa using H

lemma decreasing {d : ℝ} (hd : 0<d) : Antitone (fun i : ℕ => w d (i+1)) := by
  intro i j hij
  apply Real.rpow_le_rpow (by positivity) _ (by linarith : 0≤1+d)
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Nat.add_le_add_right hij 1

lemma finite {b : ℕ} (hb : 1<b) {d : ℝ} (hd : 0<d) (K N : ℕ) :
    |∑ i ∈ range N,w d (K+i+1)*v b (K+i+1)| ≤ w d (K+1)*(4*b) := by
  have h := weighted_suffix (fun i => v b (i+1)) (fun i => w d (i+1)) (fun _ => nn ..)
    (decreasing hd) K (D:=4*b) (fun t => (norm_sub_le ..).trans (by linarith only [initial_bound hb (K+t),initial_bound hb K])) N
  simpa [sum_range_add,smul_eq_mul,Real.norm_eq_abs] using h

lemma term_summable {d : ℝ} (hd : 0<d) (b K : ℕ) : Summable (fun i => w d (K+i+1)*v b (K+i+1)) := by
  have inj : Function.Injective (fun i : ℕ => K+i+1) := by intro a b h;change K+a+1=K+b+1 at h;omega
  apply ((all_summable hd).comp_injective inj).of_norm_bounded
  intro i
  rw [norm_mul,Real.norm_of_nonneg (nn ..)]
  simpa using mul_le_mul_of_nonneg_left (wave_norm b (K+i+1)) (nn d (K+i+1))

theorem tail {b : ℕ} (hb : 1<b) {d : ℝ} (hd : 0<d) :
    |∑' i,w d (b+i)*v b (b+i)|≤w d b*(4*b) := by
  obtain ⟨K,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b≠0)
  have H := le_of_tendsto (continuous_abs.continuousAt.tendsto.comp (term_summable hd (K+1) K).hasSum.tendsto_sum_nat)
    (Eventually.of_forall (finite hb hd K))
  simpa [Function.comp_def,show ∀ i : ℕ,K+1+i=K+i+1 by omega] using H

lemma budget {d : ℝ} (hd : 0<d) {b : ℕ} (hb : 0<b) : w d b*b≤1 := by
  have h1 : (1:ℝ)≤b := by exact_mod_cast hb
  have hi : 1/(b:ℝ)≤1 := (div_le_one (by positivity)).mpr h1
  have h := Real.rpow_le_rpow_of_exponent_ge (by positivity : 0<1/(b:ℝ)) hi (show 1≤1+d by linarith)
  unfold w
  rw [Real.rpow_one] at h
  apply (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg b)).trans
  rw [div_mul_cancel₀ _ (by positivity : (b:ℝ)≠0)]

#print axioms tail
#print axioms budget
end Arxiv.«2501.03234».ThetaHardyUpperWedgeRows
