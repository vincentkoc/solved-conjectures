import ThetaAllMultiplesProfile
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

/-! A definite loss from the outer cotangent on a fixed subinterval. -/
namespace Arxiv.«2501.03234».ThetaDiagonalOuterDeficit
open Real Set Filter Finset ThetaDiagonalProfile ThetaAllMultiplesProfile
noncomputable section

def loss (x : ℝ) := (L/x-kernel x)*multiple x

theorem kernel_nonneg {x : ℝ} (hx : 0<x) : 0≤kernel x := by
  by_cases h : 1≤x
  · rw [vanishes h]
  · have hy : π*x/2<π/2 := by nlinarith only [mul_lt_mul_of_pos_left (lt_of_not_ge h) pi_pos]
    have hz : 0<π*x/2 := by positivity
    unfold kernel;rw [min_eq_left (lt_of_not_ge h).le]
    exact (div_pos (cos_pos_of_mem_Ioo ⟨by linarith only [hz,pi_pos],hy⟩)
      (sin_pos_of_pos_of_lt_pi hz (by linarith only [hy,pi_pos]))).le

theorem kernel_upper {x : ℝ} (hx : 0<x) : kernel x≤L/x := by
  by_cases h : 1≤x
  · rw [vanishes h];dsimp [L];positivity
  · let y := π*x/2
    have hy : 0<y := by dsimp [y];positivity
    have hy' : y<π/2 := by dsimp [y];nlinarith only [mul_lt_mul_of_pos_left (lt_of_not_ge h) pi_pos]
    have hh := inv_anti₀ hy (le_tan hy.le hy')
    rw [tan_eq_sin_div_cos,inv_div] at hh
    unfold kernel;rw [min_eq_left (lt_of_not_ge h).le]
    apply hh.trans_eq;dsimp [L,y];rw [inv_div];ring

theorem loss_nonneg {x : ℝ} (hx : 0<x) : 0≤loss x :=
  mul_nonneg (sub_nonneg.mpr (kernel_upper hx)) (tsum_nonneg (fun _ => kernel_nonneg (by positivity)))

theorem lower {x : ℝ} (hx : x∈Set.Icc (2/3:ℝ) (3/4)) : 1/40≤loss x := by
  have hx' : 0<x := by linarith only [hx.1]
  have hx1 : x≤1 := by linarith only [hx.2]
  let a := π/2-π*x/2
  have hl : π/8≤a := by dsimp [a];nlinarith only [mul_le_mul_of_nonneg_left hx.2 pi_pos.le]
  have hu : a≤π/6 := by dsimp [a];nlinarith only [mul_le_mul_of_nonneg_left hx.1 pi_pos.le]
  have hk : kernel x=tan a := by
    unfold kernel;dsimp [a];rw [min_eq_left hx1,tan_pi_div_two_sub,tan_eq_sin_div_cos,inv_div]
  have hlo : 3/8≤kernel x := by
    rw [hk];apply le_trans _ (le_tan (by linarith only [hl,pi_pos]) (by linarith only [hu,pi_pos]))
    linarith only [hl,pi_gt_three]
  have hup : kernel x≤3/5 := by
    have hh := strictMonoOn_tan.monotoneOn (a:=a) (b:=π/6)
      ⟨by linarith only [hl,pi_pos],by linarith only [hu,pi_pos]⟩
      ⟨by linarith only [pi_pos],by linarith only [pi_pos]⟩ hu
    rw [←hk,tan_pi_div_six] at hh
    apply hh.trans
    rw [div_le_iff₀ (by positivity : 0<√3)]
    have hroot : (5/3:ℝ)≤√3 := by rw [Real.le_sqrt (by norm_num) (by norm_num)];norm_num
    linarith only [hroot]
  have hL : 2/3≤L/x := by
    dsimp [L];rw [le_div_iff₀ hx',le_div_iff₀ pi_pos]
    nlinarith only [mul_le_mul_of_nonneg_left hx.2 pi_pos.le,pi_lt_four]
  have hsum : kernel x ≤ multiple x := by
    have H := finite (N:=1) hx' (by push_cast;linarith only [hx.1])
    simpa only [sum_range_one,Nat.cast_zero,mul_zero,zero_add,one_mul] using H.ge
  unfold loss
  apply le_trans _ (mul_le_mul (show (1:ℝ)/15≤L/x-kernel x by linarith only [hL,hup]) (hlo.trans hsum)
    (by norm_num) (sub_nonneg.mpr (kernel_upper hx')))
  norm_num

#print axioms lower
end
end Arxiv.«2501.03234».ThetaDiagonalOuterDeficit
