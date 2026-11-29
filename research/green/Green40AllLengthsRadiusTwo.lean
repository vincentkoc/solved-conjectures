import Green40ThresholdPeaks
import Green40RedundancyCutoff

/-! # Green's length-limsup covering density at radius two -/

open Filter Topology Green40 Green33BinaryBasisConstant Green40CodeBasisThreshold
  Green40RedundancyCutoff Green40ThresholdPeaks Green40PlateauDensity
open scoped ENNReal

namespace Green40AllLengthsRadiusTwo

/-- The length-limsup at radius two is the square of the even-dimensional
binary two-basis coefficient. Odd-dimensional thresholds supply peaks of two. -/
theorem f_all_two_of_limit {c : ℝ} (lo : Real.sqrt 2≤c)
    (hc : Tendsto (fun m => (basisSize (2*m):ℝ)/2^m) atTop (𝓝 c)) :
    f_all 2=ENNReal.ofReal (c^2) := by
  have bnd : (2:ℝ≥0∞)≤ENNReal.ofReal (c^2) := by
    rw [←ENNReal.ofReal_ofNat 2]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [Real.sq_sqrt (show (0:ℝ)≤2 by norm_num),Real.sqrt_nonneg 2]
  unfold f_all
  apply le_antisymm
  · apply (limsup_le_iff).mpr
    intro y hy
    obtain ⟨A,hA⟩ := eventually_atTop.mp (odd_peak.eventually_lt_const (bnd.trans_lt hy))
    obtain ⟨B,hB⟩ := eventually_atTop.mp ((even_peak hc).eventually_lt_const hy)
    filter_upwards [last_tendsto.eventually_ge_atTop (2*(A+B))] with N hN
    let m := last N / 2
    have hma : A ≤ m := by dsimp [m]; omega
    have hmb : B ≤ m := by dsimp [m]; omega
    rw [density_exact]
    have hlen := (bounds N).2
    apply (ratio_mono (last N) (show N≤basisSize (last N+1) by omega)).trans_lt
    rcases Nat.mod_two_eq_zero_or_one (last N) with e|e
    · have eq : last N=2*m := by dsimp [m]; omega
      rw [eq]; exact hA m hma
    · have eq : last N=2*m+1 := by dsimp [m]; omega
      rw [eq,show 2*m+1+1=2*(m+1) by omega]; exact hB m hmb
  · apply (le_limsup_iff).mpr
    intro y hy
    rw [frequently_atTop]
    intro B
    have unb : Tendsto (fun m : ℕ => 2*(m+1)) atTop atTop :=
      tendsto_atTop_atTop.mpr fun k => ⟨k,fun m hm => by omega⟩
    have grow := size_unbounded.comp unb
    obtain ⟨m,hm,hs⟩ := (((even_predecessor_peak hc).eventually_const_lt hy).and
      (grow.eventually_ge_atTop (B+2))).exists
    change B+2 ≤ basisSize (2*(m+1)) at hs
    refine ⟨basisSize (2*(m+1))-2,by omega,hm.trans_le (density_ge ?_)⟩
    rw [show 2*m+1+1=2*(m+1) by omega]
    omega

/-- Scope at the pinned declaration: the limit is taken over *all lengths* at
fixed radius two; the constant on the right is a limit over even redundancies. -/
theorem f_all_two :
    ∃ c : ℝ, Real.sqrt 2 ≤ c ∧ c ≤ 51/32 ∧
      Tendsto (fun m => (basisSize (2*m):ℝ)/2^m) atTop (𝓝 c) ∧
      f_all 2=ENNReal.ofReal (c^2) := by
  obtain ⟨c,lo,hi,hc⟩ := even_binary_constant
  exact ⟨c,lo,hi,hc,f_all_two_of_limit lo hc⟩

/-- Explicit bounds on Green's length-limsup density. -/
theorem f_all_two_bounds : 2≤f_all 2 ∧ f_all 2≤(2601/1024:ℝ≥0∞) := by
  obtain ⟨c,lo,hi,_,eq⟩ := f_all_two
  rw [eq,←ENNReal.ofReal_ofNat 2]
  constructor
  · apply ENNReal.ofReal_le_ofReal
    nlinarith [Real.sq_sqrt (show (0:ℝ)≤2 by norm_num),Real.sqrt_nonneg 2]
  · have h : c^2 ≤ (2601:ℝ)/1024 := by nlinarith [Real.sqrt_nonneg 2]
    have e := ENNReal.ofReal_le_ofReal h
    rw [ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_ofNat,ENNReal.ofReal_ofNat] at e
    exact e

#print axioms f_all_two_of_limit
#print axioms f_all_two
#print axioms f_all_two_bounds
end Green40AllLengthsRadiusTwo
