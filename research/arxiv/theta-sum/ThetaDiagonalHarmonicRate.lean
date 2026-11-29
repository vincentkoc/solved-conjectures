import ThetaDiagonalConstant

/-! Effective harmonic error for the odd multiples in the divisible theta diagonal. -/
namespace Arxiv.«2501.03234».ThetaDiagonalHarmonicRate
open Filter Real Finset ThetaDivisibleDiagonal ThetaDiagonalConstant
open scoped Topology
noncomputable section

def remainder (n : ℕ) := oddHarmonic n-log (2*(n:ℝ))/2

theorem step {n : ℕ} (hn : 0<n) :
    |remainder (n+1)-remainder n|≤(1/(n:ℝ)-1/(n+1))/2 := by
  have h : 0<(n:ℝ) := by exact_mod_cast hn
  have h' : 0<(n:ℝ)+1 := by positivity
  have hu := log_le_sub_one_of_pos (div_pos h' h)
  have hl := log_le_sub_one_of_pos (div_pos h h')
  rw [log_div h'.ne' h.ne',show ((n:ℝ)+1)/n-1=1/n by field_simp;ring] at hu
  rw [log_div h.ne' h'.ne',show (n:ℝ)/(n+1)-1= -(1/(n+1)) by field_simp;ring] at hl
  have hs : oddHarmonic (n+1)=oddHarmonic n+(2*(n:ℝ)+1)⁻¹ := sum_range_succ ..
  have hlow : 1/(2*((n:ℝ)+1))≤1/(2*(n:ℝ)+1) := by gcongr; linarith
  have hhigh : 1/(2*(n:ℝ)+1)≤1/(2*(n:ℝ)) := by gcongr; linarith
  unfold remainder
  rw [hs,Nat.cast_add_one,log_mul (by norm_num) h'.ne',log_mul (by norm_num) h.ne',abs_le]
  rw [div_mul_eq_div_div_swap] at hlow hhigh
  simp only [one_div] at *
  constructor <;> linarith only [hu,hl,hlow,hhigh]

theorem telescope {n m : ℕ} (hn : 0<n) (hm : n≤ m) :
    |remainder m-remainder n|≤(1/(n:ℝ)-1/(m:ℝ))/2 := by
  induction m,hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have T := (abs_sub_le (remainder (m+1)) (remainder m) (remainder n)).trans
      (add_le_add (step (hn.trans_le hm)) ih)
    apply T.trans_eq
    push_cast
    ring

theorem original {n : ℕ} (hn : 0<n) :
    |remainder n-(eulerMascheroniConstant+log 2)/2|≤1/(2*(n:ℝ)) := by
  have h := (odd_harmonic_constant.sub_const (remainder n)).abs
  rw [abs_sub_comm]
  apply le_of_tendsto h
  filter_upwards [eventually_ge_atTop n] with m hm
  apply (telescope hn hm).trans
  have hm' : 0≤1/(m:ℝ) := by positivity
  rw [div_mul_eq_div_div_swap]
  linarith

#print axioms step
#print axioms original
end
end Arxiv.«2501.03234».ThetaDiagonalHarmonicRate
