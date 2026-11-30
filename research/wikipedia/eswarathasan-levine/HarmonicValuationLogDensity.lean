import HarmonicValuationCesaro

/-! # Logarithmic density of every valuation tail at arbitrary cutoffs -/

open Filter Finset
open scoped Topology

namespace EswarathasanLevineConjecture.ValuationLevels

theorem tailWeight_mono (p k : ℕ) : Monotone (tailWeight p k) := by
  intro N M h
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h)
  intro n _ _
  split <;> positivity

theorem logarithmic_tail_density {p : ℕ} (hp : p.Prime) (k : ℕ) :
    Tendsto (fun N : ℕ => tailWeight p k N/Real.log N) atTop
      (𝓝 (logMass p k/Real.log p)) := by
  let m := Nat.log p
  have top : Tendsto m atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop (p^b)] with n hn
    exact (Nat.le_log_iff_pow_le hp.one_lt ((pow_pos hp.pos b).trans_le hn).ne').mpr hn
  have corr : Tendsto (fun j : ℕ => 1+(1:ℝ)/j) atTop (𝓝 1) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).const_add 1
  have hi : Tendsto (fun j : ℕ => tailWeight p k (p^(j+1))/(j:ℝ)) atTop (𝓝 (logMass p k)) := by
    have shifted := (tendsto_add_atTop_iff_nat (f:=fun j : ℕ => tailWeight p k (p^j)/(j:ℝ)) 1).mpr
      (all_powers_weight hp k)
    have lim := shifted.mul corr
    rw [mul_one] at lim
    apply lim.congr'
    filter_upwards [eventually_gt_atTop 0] with j hj
    change (tailWeight p k (p^(j+1))/((j+1:ℕ):ℝ)) * (1+1/(j:ℝ))=_
    have : 0<(j:ℝ) := by exact_mod_cast hj
    push_cast
    field_simp
    <;> ring
  have w : Tendsto (fun N : ℕ => tailWeight p k N/(m N:ℝ)) atTop (𝓝 (logMass p k)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ((all_powers_weight hp k).comp top) (hi.comp top)
    · filter_upwards [eventually_gt_atTop 0] with n hn
      exact div_le_div_of_nonneg_right (tailWeight_mono p k (Nat.pow_log_le_self _ hn.ne')) (by positivity)
    · filter_upwards with n
      exact div_le_div_of_nonneg_right (tailWeight_mono p k (Nat.lt_pow_succ_log_self hp.one_lt n).le) (by positivity)
  have posp : 0<(p:ℝ) := by exact_mod_cast hp.pos
  have lpos : 0<Real.log (p:ℝ) := Real.log_pos (by exact_mod_cast hp.one_lt)
  have loglim : Tendsto (fun N : ℕ => Real.log N/(m N:ℝ)) atTop (𝓝 (Real.log p)) := by
    have hi' := (corr.mul_const (Real.log (p:ℝ))).comp top
    rw [one_mul] at hi'
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi'
    · filter_upwards [eventually_gt_atTop 0,top.eventually_gt_atTop 0] with n hn hm
      have h : (p:ℝ)^(m n)≤(n:ℝ) := by exact_mod_cast Nat.pow_log_le_self p hn.ne'
      have b := Real.log_le_log (pow_pos posp _) h
      rw [Real.log_pow] at b
      exact (le_div_iff₀ (by exact_mod_cast hm : 0<(m n:ℝ))).mpr (by linarith)
    · filter_upwards [eventually_gt_atTop 0,top.eventually_gt_atTop 0] with n hn hm
      have h : (n:ℝ)≤(p:ℝ)^(m n+1) := by exact_mod_cast (Nat.lt_pow_succ_log_self hp.one_lt n).le
      have b := Real.log_le_log (show 0<(n:ℝ) by exact_mod_cast hn) h
      rw [Real.log_pow, Nat.cast_add,Nat.cast_one] at b
      change Real.log (n:ℝ)/(m n:ℝ)≤(1+1/(m n:ℝ))*Real.log p
      have hm' : 0<(m n:ℝ) := by exact_mod_cast hm
      apply (div_le_iff₀ hm').mpr
      calc
        _ ≤ ((m n:ℝ)+1)*Real.log p := b
        _ = _ := by field_simp [hm'.ne']
  apply (w.div loglim lpos.ne').congr'
  filter_upwards [top.eventually_gt_atTop 0] with n hm
  change (tailWeight p k n/(m n:ℝ))/(Real.log (n:ℝ)/(m n:ℝ))=_
  field_simp [show (m n:ℝ)≠0 by exact_mod_cast hm.ne']

end EswarathasanLevineConjecture.ValuationLevels

#print axioms EswarathasanLevineConjecture.ValuationLevels.tailWeight_mono
#print axioms EswarathasanLevineConjecture.ValuationLevels.logarithmic_tail_density
