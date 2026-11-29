import HosoyaRoughReturnStepBound
import HosoyaRoughTranslatedParameters

/-! The logarithmic cost of simultaneously sifting the two Hosoya neighbors. -/
namespace Arxiv.«2211.10788».NeighborRoughGaps
open Finset

def gapLength (h : ℕ) := returnStep (valueLimit h) (radius h) *
    parameterWindow (valueLimit h) (depthParameter h)

private theorem window_log (Y l : ℕ) :
    Real.log (parameterWindow Y l:ℝ) ≤
      10*((sieveOrder l:ℝ)+1)*(1+Real.log ((Y:ℝ)+2)) := by
  let m := sieveOrder l
  let E := sieveError Y l
  have Epos : 0<E := by dsimp [E,sieveError];positivity
  have inc : (E:ℝ)+2 ≤ 3*E := by
    have H : (1:ℝ)≤E := by exact_mod_cast Epos
    linarith
  have logPlus := Real.log_le_log (show 0<(E:ℝ)+2 by positivity) inc
  have Ep : (E:ℝ)≠0 := by exact_mod_cast Epos.ne'
  rw [Real.log_mul (by norm_num) Ep] at logPlus
  have e : Real.log (E:ℝ) = Real.log ((m:ℝ)+1) + (m:ℝ)*2*Real.log ((Y:ℝ)+2) := by
    dsimp [E,sieveError,m]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow]
    ring
  have l2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have l3 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)
  have lm := Real.log_le_sub_one_of_pos (show (0:ℝ)<(m:ℝ)+1 by positivity)
  have yp : 0≤Real.log ((Y:ℝ)+2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) Y])
  have ml : l ≤ m := by dsimp [m,sieveOrder];omega
  have ml' : (l:ℝ)≤ m := by exact_mod_cast ml
  have major : Real.log (parameterWindow Y l:ℝ) =
      Real.log 2 + Real.log ((E:ℝ)+2) + (l:ℝ)*Real.log 2 := by
    dsimp [parameterWindow,E]
    push_cast
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by norm_num) (by positivity),Real.log_pow]
  change _ ≤ 10*((m:ℝ)+1)*(1+_)
  rw [major]
  nlinarith only [logPlus,e,l2,l3,lm,yp,ml',Nat.cast_nonneg (α:=ℝ) m,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) yp,
    mul_le_mul_of_nonneg_left l2 (Nat.cast_nonneg (α:=ℝ) l)]

theorem gap_length_pos (h : ℕ) : 0<gapLength h := by
  apply Nat.mul_pos (return_step_pos ..)
  unfold parameterWindow
  positivity

theorem gap_length_log {h : ℕ} (hh : 2≤h) :
    Real.log (gapLength h:ℝ) ≤ 1000000000*radius h := by
  let R := radius h
  let Y := valueLimit h
  let l := depthParameter h
  let m := sieveOrder l
  have hp : 0<h := by omega
  have Rpos : 0<R := by dsimp [R];rw [radius_power];positivity
  have hR : h≤R := by
    change h≤radius h
    rw [radius_power]
    exact Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have cost : l*h≤801*R := by
    have div := Nat.div_mul_le_self (800*R) h
    change (800*R/h+1)*h ≤ _
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have depth : (m+1)*h≤3208*R := by
    dsimp [m,sieveOrder]
    nlinarith only [cost,hR]
  have depth' : ((m:ℝ)+1)*h ≤ 3208*R := by exact_mod_cast depth
  have hR' : (1:ℝ)≤R := by exact_mod_cast Rpos
  have hpositive : (1:ℝ)≤h := by exact_mod_cast hp
  have logR : Real.log (R:ℝ) ≤ 8192*h := by
    dsimp [R];rw [radius_power,Nat.cast_pow,Real.log_pow]
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)) (Nat.cast_nonneg (α:=ℝ) h)]
  have Ylim : Y≤R^3 := by
    change h*R^2 ≤ R^3
    calc
      _ ≤ R*R^2 := Nat.mul_le_mul_right (R^2) hR
      _ = R^3 := by ring
  have prodpos : (0:ℝ)<(R:ℝ)^3 := by positivity
  have prodone : (1:ℝ)≤(R:ℝ)^3 := one_le_pow₀ hR'
  have Ylim' : (Y:ℝ)≤(R:ℝ)^3 := by exact_mod_cast Ylim
  have ly := Real.log_le_log (show (0:ℝ)<(Y:ℝ)+2 by positivity)
    (show (Y:ℝ)+2≤3*(R:ℝ)^3 by linarith)
  rw [Real.log_mul (by norm_num) prodpos.ne',Real.log_pow] at ly
  have H : 1+Real.log ((Y:ℝ)+2) ≤ 25000*(h:ℝ) := by
    norm_num at ly
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<3)]
  have w := window_log Y l
  have bound := mul_le_mul_of_nonneg_left H (show 0≤10*((m:ℝ)+1) by positivity)
  have per := return_step_log hh
  have r := return_step_pos Y R
  have wp : 0<parameterWindow Y l := by unfold parameterWindow;positivity
  change Real.log ((returnStep Y R*parameterWindow Y l:ℕ):ℝ) ≤ 1000000000*R
  rw [Nat.cast_mul,Real.log_mul (by positivity) (by positivity)]
  change _ ≤ 10*((m:ℝ)+1)*(1+Real.log ((Y:ℝ)+2)) at w
  change Real.log (returnStep Y R:ℝ) ≤ 1300*(R:ℝ) at per
  nlinarith only [w,per,bound,depth',hR']

#print axioms gap_length_pos
#print axioms gap_length_log
end Arxiv.«2211.10788».NeighborRoughGaps
