import ThetaPrimorialSmallDivisors
import ThetaPrimeDensity
import ThetaHorizontalShellDecay

/-! A squarefree family with more than square-root many aligned divisors at a quadratic logarithmic budget. -/
namespace Arxiv.«2501.03234».ThetaSquarefreeEndpoint
open Finset Real Filter ThetaShortDivisorEuler ThetaPrimorialSmallDivisors
noncomputable section

def steps (a : ℕ) := 2^a
def side (a : ℕ) := 32*(a+1)*steps a
def radius (a : ℕ) := (side a)^(steps a)
def carrier (a : ℕ) := primorial ((side a)^2)

theorem products : ∀ᶠ a : ℕ in atTop,
    2^(steps a)*radius a ≤ (divisorsTo (carrier a) ((radius a)^2)).card ∧
    log (carrier a:ℝ)≤8192*(log ((radius a:ℝ)^2))^2 := by
  obtain ⟨a₀,ha₀⟩ := eventually_atTop.mp ThetaPrimeDensity.prime_count_lower
  filter_upwards [eventually_ge_atTop (max 1 a₀),ThetaHorizontalShellDecay.absorb
    (K:=32) (δ:=1) (by norm_num) (by norm_num) 1] with a ha hfit
  have ha₁ : 1≤a := (le_max_left ..).trans ha
  let t := steps a
  let U := side a
  let y := U^2
  let M := y.primeCounting
  have ht : 0<t := Nat.two_pow_pos _
  have ht₁ : 1≤t := ht
  have hU : t≤U := by dsimp [U,side];nlinarith only [Nat.mul_le_mul_right t (show 1≤32*(a+1) by omega)]
  have hu : 0<U := ht.trans_le hU
  have hy : a₀≤y := by
    have h := ((le_max_right 1 a₀).trans ha).trans (Nat.lt_two_pow_self (n:=a)).le
    exact (h.trans hU).trans (Nat.le_self_pow (by decide : 2≠0) U)
  have ht' : (t:ℝ)=(2:ℝ)^a := by simp [t,steps]
  have hU' : (U:ℝ)=32*((a:ℝ)+1)*t := by simp [U,side,t]
  have hU₁ : 0<(U:ℝ) := by exact_mod_cast hu
  have hU₂ : (U:ℝ)≤(t:ℝ)^2 := by
    rw [rpow_one,pow_one,←ht'] at hfit
    rw [hU'];nlinarith only [mul_le_mul_of_nonneg_right hfit (Nat.cast_nonneg (α:=ℝ) t)]
  have htR : (0:ℝ)<t := by exact_mod_cast ht
  have hl₂ : 0<log 2 := log_pos (by norm_num)
  have hlog₂ : (1:ℝ)/2≤log 2 := by linarith only [log_two_gt_d9]
  have hlogU : log (U:ℝ)≤2*(a:ℝ)*log 2 := by
    have h := log_le_log hU₁ hU₂
    rw [log_pow,ht',log_pow] at h
    push_cast at h
    linarith
  have hlogU' : (a:ℝ)*log 2≤log (U:ℝ) := by
    have h := log_le_log htR (show (t:ℝ)≤U by exact_mod_cast hU)
    rwa [ht',log_pow] at h
  have hpri := ha₀ y hy
  change log 2/2*(y:ℝ) ≤ (M:ℝ)*log (y:ℝ) at hpri
  rw [show (y:ℝ)=(U:ℝ)^2 by simp [y],log_pow,Nat.cast_ofNat] at hpri
  have H : (U:ℝ)^2≤8*(a:ℝ)*M := by
    apply le_of_mul_le_mul_right (a:=log 2) _ hl₂
    nlinarith only [hpri,mul_le_mul_of_nonneg_left hlogU (Nat.cast_nonneg (α:=ℝ) M)]
  have hM : 2*(t:ℝ)*(2*U)≤M := by
    apply le_of_mul_le_mul_right (a:=8*((a:ℝ)+1)) _ (by positivity)
    have he : 2*(t:ℝ)*(2*U)*(8*((a:ℝ)+1))=(U:ℝ)^2 := by rw [hU'];ring
    rw [he];nlinarith only [H,Nat.cast_nonneg (α:=ℝ) M]
  constructor
  · have hchoose := choose_lower ht (z:=2*(U:ℝ)) (by
      have h : (1:ℝ)≤U := by exact_mod_cast hu
      linarith) hM
    have hpow : (2*U)^t≤M.choose t := by exact_mod_cast hchoose
    have hsize : y^t=(radius a)^2 := by dsimp [radius,y,U,t];rw [←pow_mul,←pow_mul,Nat.mul_comm]
    have hcount := count y t
    rw [hsize] at hcount
    rw [mul_pow] at hpow
    exact hpow.trans hcount
  · have hc : (carrier a:ℝ)≤(4:ℝ)^y := by exact_mod_cast primorial_le_four_pow y
    have h := log_le_log (by exact_mod_cast primorial_pos y : (0:ℝ)<carrier a) hc
    rw [log_pow,show (y:ℝ)=(U:ℝ)^2 by simp [y]] at h
    have h4 : log 4≤2 := by rw [show (4:ℝ)=2^2 by norm_num,log_pow];norm_num;linarith only [log_two_lt_d9]
    have he : log ((radius a:ℝ)^2)=2*(t:ℝ)*log U := by simp [radius,U,t,log_pow];ring
    have hbase : (U:ℝ)≤64*(2*(t:ℝ)*log U) := by
      have hA : (1:ℝ)≤a := by exact_mod_cast ha₁
      have hh : (a:ℝ)/2≤log U := by nlinarith only [hlogU',mul_le_mul_of_nonneg_left hlog₂ (Nat.cast_nonneg (α:=ℝ) a)]
      conv_lhs => rw [hU']
      nlinarith only [mul_le_mul_of_nonneg_right hh htR.le,mul_le_mul_of_nonneg_right hA htR.le]
    rw [he]
    nlinarith only [h,mul_le_mul_of_nonneg_left h4 (sq_nonneg (U:ℝ)),pow_le_pow_left₀ hU₁.le hbase 2]

#print axioms products
end
end Arxiv.«2501.03234».ThetaSquarefreeEndpoint
