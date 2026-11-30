import Green40HarmonicDensityDistribution

/-! # A sharp frequency bound for every multiplicative density interval -/

open Filter Finset Topology Green40 Green40SupportingClassDensities Green40LogarithmicScale
  Green40LogarithmicCutLaw Green40HarmonicDensityDistribution
open scoped Classical

namespace Green40DensityBandFrequency

/-- Each redundancy class contributes the CDF of a log-uniform variable on [c,2c]. -/
theorem slice_eq {c x : ℝ} (hc : 0<c) (hx : 0<x) :
    Green40LogarithmicCutLaw.slice c x = max 0 (min (Real.log 2) (Real.log (x/c))) := by
  rw [Green40LogarithmicCutLaw.slice,Real.log_mul (by norm_num) hc.ne',Real.log_div hx.ne' hc.ne']
  have := Real.log_nonneg (by norm_num : (1:ℝ)≤2)
  simp only [max_def,min_def]
  split_ifs <;> linarith

theorem distribution_formula {R : ℕ} (hr : 0 < R) {x : ℝ} (hx : 0 < x) :
    distribution R x =
      (∑ j : Fin R, max 0 (min (Real.log 2) (Real.log (x/classDensity R j.val))))/(R*Real.log 2) := by
  simp only [distribution,if_pos hx]
  congr 1
  exact Finset.sum_congr rfl fun j _ => slice_eq (zero_lt_one.trans_le (one_le_classDensity hr j.val)) hx

private theorem truncated_diff {t a b : ℝ} (hab : a ≤ b) (ht : 0 ≤ t) :
    0 ≤ max 0 (min t b) - max 0 (min t a) ∧ max 0 (min t b)-max 0 (min t a) ≤ b-a := by
  simp only [min_def,max_def]
  split_ifs <;> constructor <;> linarith

theorem band_bound {R : ℕ} (hr : 0 < R) {a b : ℝ} (ha : 0<a) (hab : a≤b) :
    0 ≤ distribution R b - distribution R a ∧
    distribution R b - distribution R a ≤ Real.log (b/a)/Real.log 2 := by
  have hb := ha.trans_le hab
  have lp := Real.log_pos (by norm_num : (1:ℝ)<2)
  have δ := Real.log_le_log ha hab
  let T := fun j : Fin R => Green40LogarithmicCutLaw.slice (classDensity R j.val) b -
    Green40LogarithmicCutLaw.slice (classDensity R j.val) a
  have term (j : Fin R) : 0 ≤ T j ∧ T j ≤ Real.log (b/a) := by
    have cp := zero_lt_one.trans_le (one_le_classDensity hr j.val)
    simp only [T,slice_eq cp hb,slice_eq cp ha,Real.log_div hb.ne' cp.ne',Real.log_div ha.ne' cp.ne',
      Real.log_div hb.ne' ha.ne']
    have s := truncated_diff (sub_le_sub_right δ (Real.log (classDensity R j.val))) lp.le
    exact ⟨s.1,by linarith only [s.2]⟩
  have rep : distribution R b-distribution R a = (∑ j, T j)/(R*Real.log 2) := by
    simp only [distribution,if_pos hb,if_pos ha,T,Finset.sum_sub_distrib,sub_div]
  rw [rep]
  have rp : 0 < (R : ℝ) := by exact_mod_cast hr
  refine ⟨div_nonneg (Finset.sum_nonneg fun j _ => (term j).1) (mul_pos rp lp).le,?_⟩
  have sum := Finset.sum_le_sum (s:=(univ : Finset (Fin R))) (fun j _ => (term j).2)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at sum
  apply (div_le_div_iff₀ (mul_pos rp lp) lp).mpr
  nlinarith only [mul_le_mul_of_nonneg_right sum lp.le]

theorem band_limit {R : ℕ} (hr : 0 < R) {a b : ℝ} (hab : a ≤ b) :
    Tendsto (fun N : ℕ => (∑ n ∈ range N, if a < (minDensity n R).toReal ∧
      (minDensity n R).toReal ≤ b then (1:ℝ)/n else 0)/Real.log N) atTop
      (𝓝 (distribution R b-distribution R a)) := by
  apply ((harmonic_distribution hr b).sub (harmonic_distribution hr a)).congr
  intro N
  rw [←sub_div]
  unfold harmonicMass
  rw [←Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  split_ifs <;> grind

theorem radius_one_sharp {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) (hb : b ≤ 2) :
    distribution 1 b-distribution 1 a = Real.log (b/a)/Real.log 2 := by
  have pa := zero_lt_one.trans_le ha
  rw [radius_one_frequency (ha.trans hab) hb,radius_one_frequency ha (hab.trans hb),
    Real.log_div (pa.trans_le hab).ne' pa.ne',sub_div]

#print axioms distribution_formula
#print axioms band_bound
#print axioms band_limit
#print axioms radius_one_sharp
end Green40DensityBandFrequency
