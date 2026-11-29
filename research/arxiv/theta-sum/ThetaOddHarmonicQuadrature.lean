import ThetaDiagonalHarmonicRate
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Quadratic error in odd harmonic midpoint sums. -/
namespace Arxiv.«2501.03234».ThetaOddHarmonicQuadrature
open Finset Filter Real ThetaDivisibleDiagonal ThetaDiagonalConstant ThetaDiagonalHarmonicRate
open scoped Topology

private theorem rational {v : ℝ} (h : 0<v) :
    ((2*v+1)⁻¹)^3/(1-((2*v+1)⁻¹)^2)≤(1/v^2-1/(v+1)^2)/16 := by
  have ht : 0<2*v+1 := by linarith
  have ha : (2*v+1)^2-1=4*v*(v+1) := by ring
  have he : ((2*v+1)⁻¹)^3/(1-((2*v+1)⁻¹)^2)=1/(4*v*(v+1)*(2*v+1)) := by
    have hd : 1-((2*v+1)⁻¹)^2≠0 := by
      rw [sub_ne_zero];intro hh
      have ht' : (2*v+1)⁻¹<1 := inv_lt_one_of_one_lt₀ (by linarith)
      nlinarith only [hh,sq_lt_sq' ((by norm_num : (-1:ℝ)<0).trans (inv_pos.mpr ht)) ht']
    apply (div_eq_div_iff hd (by positivity)).mpr
    field_simp [ht.ne']
    <;> ring
  rw [he]
  field_simp
  <;> nlinarith only [h,sq_nonneg v,mul_nonneg (sq_nonneg v) (show 0≤v+1 by linarith)]

theorem step {n : ℕ} (hn : 0<n) :
    |remainder (n+1)-remainder n|≤(1/(n:ℝ)^2-1/((n:ℝ)+1)^2)/16 := by
  have h : 0<(n:ℝ) := by exact_mod_cast hn
  have h' : 0<(n:ℝ)+1 := by positivity
  let z := (2*(n:ℝ)+1)⁻¹
  have hz : 0<z := by dsimp [z];positivity
  have hlt : z<1 := inv_lt_one_of_one_lt₀ (by linarith)
  have ha := sum_range_sub_log_div_le (show |z|<1 by rwa [abs_of_pos hz]) 1
  have he : (1+z)/(1-z)=((n:ℝ)+1)/n := by
    rw [div_eq_div_iff (by linarith : 1-z≠0) h.ne']
    dsimp [z];field_simp;ring
  rw [he,log_div h'.ne' h.ne',abs_of_pos hz] at ha
  simp only [sum_range_one,Nat.cast_zero,mul_zero,zero_add,pow_one,div_one] at ha
  have hs : oddHarmonic (n+1)=oddHarmonic n+z := sum_range_succ ..
  unfold remainder
  rw [hs,Nat.cast_add_one,log_mul (by norm_num) h'.ne',log_mul (by norm_num) h.ne']
  rw [show oddHarmonic n+z-(log 2+log ((n:ℝ)+1))/2-(oddHarmonic n-(log 2+log (n:ℝ))/2)=
      -(1/2*(log ((n:ℝ)+1)-log (n:ℝ))-z) by ring,abs_neg]
  exact ha.trans (rational h)

theorem original {n : ℕ} (hn : 0<n) :
    |remainder n-(eulerMascheroniConstant+log 2)/2|≤1/(16*(n:ℝ)^2) := by
  have bound (m : ℕ) (hm : n≤ m) :
      |remainder m-remainder n|≤(1/(n:ℝ)^2-1/(m:ℝ)^2)/16 := by
    induction m,hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have T := (abs_sub_le (remainder (m+1)) (remainder m) (remainder n)).trans
        (add_le_add (step (hn.trans_le hm)) ih)
      apply T.trans_eq
      push_cast
      ring
  rw [abs_sub_comm]
  apply le_of_tendsto ((odd_harmonic_constant.sub_const (remainder n)).abs)
  filter_upwards [eventually_ge_atTop n] with m hm
  apply (bound m hm).trans
  rw [div_mul_eq_div_div_swap]
  linarith only [show 0≤1/(m:ℝ)^2 by positivity]

#print axioms step
#print axioms original
end Arxiv.«2501.03234».ThetaOddHarmonicQuadrature
