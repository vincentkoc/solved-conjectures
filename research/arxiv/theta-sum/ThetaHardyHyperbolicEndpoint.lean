import ThetaHardyEndpointDenominators

/-! Product cutoffs converge in L² with an explicit numerator error and a fractional denominator tail. -/
noncomputable section
open Finset Filter Topology MeasureTheory Real
namespace Arxiv.«2501.03234».ThetaHardyHyperbolicEndpoint
open ThetaHardyEndpointRows ThetaHardyEndpointNumerators ThetaHardyEndpointDenominators

def cutoff (N : ℕ) := sections N (fun b => N/b) (fun _ => 1)

theorem low_error {N : ℕ} (hN : 0 < N) (U : ℕ) :
    ‖whole U-sections U (fun b => N/b) (fun _ => 1)‖ ≤ 4*U^2/(N:ℝ) := by
  rw [whole,sections,←sum_sub_distrib]
  apply (norm_sum_le ..).trans
  have h (b : ℕ) (hb : b ∈ Icc 2 U) :
      ‖(1/(b:ℝ)) • full b-(1/(b:ℝ)) • term b (N/b)‖ ≤ 4*U/(N:ℝ) := by
    have bp := (mem_Icc.mp hb).1
    have bpos : 0 < (b:ℝ) := Nat.cast_pos.mpr (by omega)
    have npos : 0 < (N:ℝ) := Nat.cast_pos.mpr hN
    have H : (N:ℝ) < (↑(N/b)+1)*(b:ℝ) := by
      exact_mod_cast (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mp (Nat.lt_succ_self (N/b))
    rw [←smul_sub,norm_smul,Real.norm_of_nonneg (by positivity)]
    apply (mul_le_mul_of_nonneg_left (full_error bp (N/b)) (by positivity : 0 ≤ 1/(b:ℝ))).trans
    calc
      _ = 4/(↑(N/b)+1:ℝ) := by field_simp
      _ ≤ 4*b/N := (div_le_div_iff₀ (by positivity) npos).mpr (by nlinarith only [H])
      _ ≤ 4*U/N := by gcongr;exact (mem_Icc.mp hb).2
  apply (sum_le_sum h).trans
  simp only [sum_const,nsmul_eq_mul,Nat.card_Icc]
  have c : ((U+1-2:ℕ):ℝ) ≤ U := by exact_mod_cast (show U+1-2 ≤ U by omega)
  calc
    _ ≤ (U:ℝ)*(4*U/N) := mul_le_mul_of_nonneg_right c (by positivity)
    _ = _ := by ring

theorem estimate : ∃ C : ℝ, 0 ≤ C ∧ ∀ {U N : ℕ}, 0 < U → U ≤ N →
    ‖cutoff N-endpoint‖ ≤ decayAt U*C + 4*U^2/(N:ℝ) := by
  obtain ⟨C,hC,H⟩ := bounded
  obtain ⟨D,hD,J⟩ := tail
  refine ⟨C+D,add_nonneg hC hD,?_⟩
  intro U N hU hUN
  let L := sections U (fun b => N/b) (fun _ => 1)
  have l : ‖cutoff N-L‖ ≤ decayAt U*C := H U N hU hUN _
  have m : ‖L-whole U‖ ≤ 4*U^2/(N:ℝ) := by rw [norm_sub_rev];exact low_error (hU.trans_le hUN) U
  have n : ‖whole U-endpoint‖ ≤ decayAt U*D := by rw [norm_sub_rev];exact J U hU
  have t := norm_sub_le_norm_sub_add_norm_sub (cutoff N) L endpoint
  have t' := norm_sub_le_norm_sub_add_norm_sub L (whole U) endpoint
  linarith only [t,t',l,m,n]

theorem limit : Tendsto cutoff atTop (𝓝 endpoint) := by
  obtain ⟨C,_,H⟩ := estimate
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have Z : Tendsto (fun U => decayAt U*C) atTop (𝓝 0) := by simpa using decay_zero.mul_const C
  obtain ⟨U,hU,hu⟩ := ((eventually_ge_atTop 1).and (Z.eventually_lt_const (half_pos he))).exists
  have X : Tendsto (fun N : ℕ => 4*(U:ℝ)^2/(N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop U,X.eventually_lt_const (half_pos he)] with N hN h
  rw [dist_eq_norm]
  exact (H hU hN).trans_lt (by linarith)

#print axioms estimate
#print axioms limit
end Arxiv.«2501.03234».ThetaHardyHyperbolicEndpoint
