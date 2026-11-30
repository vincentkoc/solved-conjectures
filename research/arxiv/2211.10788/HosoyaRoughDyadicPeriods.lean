import HosoyaRoughTotalSieve
import HosoyaRoughReturnClass

/-! Subexponential periods avoiding all primes below a dyadic cutoff. -/
namespace Arxiv.«2211.10788».RoughReturns
open Finset Real

def cutoff (h : ℕ) := 2^(64*h)
private def threshold (h : ℕ) := cutoff h/(h^2)+1
def returnPeriod (h : ℕ) := 120 * (shiftedMultiple (cutoff h) (threshold h) (h^2))^2

private theorem parameters {h : ℕ} (hh : 2≤h) :
    4≤h^2 ∧ h^2≤cutoff h ∧ 2^h+1 ≤ threshold h ∧ ((2^h)^8)^4*h^2 ≤ cutoff h ∧
    cutoff h ≤ threshold h * (h^2) ∧ cutoff h ≤ threshold h * threshold h := by
  have hpos : 0<h^2 := by positivity
  have hp := (Nat.lt_two_pow_self (n:=h)).le
  have cmp : h^2 ≤ (2^h)^2 := Nat.pow_le_pow_left hp 2
  have big : ((2^h)^32)*h^2 ≤ cutoff h := by
    calc _ ≤ (2^h)^32*(2^h)^2 := Nat.mul_le_mul_left _ cmp
         _ = 2^(h*34) := by rw [←pow_add,←pow_mul]
         _ ≤ _ := Nat.pow_le_pow_right (by decide : 0<2) (by omega : h*34 ≤ 64*h)
  have cap : h^2≤cutoff h := (Nat.le_mul_of_pos_left _ (by positivity)).trans big
  have pcut : 2^h ≤ cutoff h/h^2 := (Nat.le_div_iff_mul_le hpos).mpr
    ((Nat.mul_le_mul_right _ (show 2^h≤(2^h)^32 by
      simpa only [pow_one] using Nat.pow_le_pow_right (show 0<2^h by positivity) (by decide : 1≤32))).trans big)
  have kk : h^2≤threshold h := by
    have lt : h^2≤(2^h)^32 := cmp.trans (Nat.pow_le_pow_right (by positivity) (by decide : 2≤32))
    exact ((Nat.le_div_iff_mul_le hpos).mpr ((Nat.mul_le_mul_right _ lt).trans big)).trans (Nat.le_succ _)
  have cover : cutoff h ≤ threshold h * (h^2) := by
    have e := Nat.div_add_mod' (cutoff h) (h^2)
    have lt := Nat.mod_lt (cutoff h) hpos
    dsimp [threshold];rw [Nat.add_mul,one_mul];omega
  exact ⟨by nlinarith,cap,Nat.succ_le_succ pcut,by rwa [←pow_mul (2^h) 8 4],cover,
    cover.trans (Nat.mul_le_mul_left _ kk)⟩

theorem returnPeriod_pos (h : ℕ) : 0<returnPeriod h :=
  Nat.mul_pos (by decide) (pow_pos (shiftedMultiple_pos ..) 2)

theorem returnPeriod_periodic {h p : ℕ} (hh : 2≤h) (lt : p<cutoff h) (hp : p.Prime) :
    Function.Periodic (fun n => lucasFibonacciSum n%p) (returnPeriod h) := by
  obtain ⟨_,_,_,_,cover,sq⟩ := parameters hh
  apply upper_common_period (y:=cutoff h-1) ?_ ?_ (Nat.mem_primesLE.mpr ⟨by omega,hp⟩)
  · intro q mem large
    have lt := Nat.le_of_mem_primesLE mem
    apply shifted_dvd_multiple (by omega) (by omega) sq cover
    exact Or.inl (by simpa only [Nat.sub_add_cancel (by omega : 1≤q)] using Nat.prime_of_mem_primesLE mem)
  · intro q mem large
    have lt := Nat.le_of_mem_primesLE mem
    have pos : 0<cutoff h := by dsimp [cutoff];positivity
    exact shifted_dvd_multiple (by omega) (by omega) sq cover (Or.inr (by simpa using Nat.prime_of_mem_primesLE mem))

theorem returnPeriod_rough {h n : ℕ} (hh : 2≤h) (div : returnPeriod h ∣ n) :
    ∀ p < cutoff h, p.Prime → ¬p ∣ lucasFibonacciSum n := by
  intro p lt hp bad
  obtain ⟨v,hv⟩ := div
  have atZero := (returnPeriod_periodic hh lt hp).nat_mul v 0
  change lucasFibonacciSum (0+v*returnPeriod h) ≡ lucasFibonacciSum 0 [MOD p] at atZero
  rw [Nat.zero_add,Nat.mul_comm v,←hv,lucas_fibonacci_sum_zero] at atZero
  exact hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp (atZero.symm.trans (Nat.modEq_zero_iff_dvd.mpr bad)))

noncomputable def periodConstant := 1000000 * (1+averageConstant)

theorem returnPeriod_log {h : ℕ} (hh : 2≤h) :
    (h:ℝ) * log (returnPeriod h) ≤ periodConstant * cutoff h * (1+log h) := by
  obtain ⟨hk,cap,ht,hy,_,_⟩ := parameters hh
  let Z := cutoff h
  let T := threshold h
  let S := totalFactors Z T (h^2)
  have hZ : 0<Z := by dsimp [Z,cutoff];positivity
  have R : (h:ℝ)^2*(T:ℝ) ≤ 2*Z := by
    have small := Nat.div_mul_le_self Z (h^2)
    have ineq : T*h^2 ≤ 2*Z := by
      change (Z/h^2+1)*h^2 ≤ 2*Z
      rw [add_mul,one_mul];change h^2≤Z at cap;omega
    exact_mod_cast (show h^2*T ≤ 2*Z by rwa [mul_comm] )
  have count := total_sieve_bound hk cap (show 1<2^h by exact one_lt_pow₀ (by decide) (by omega)) ht hy
  have lc : log (Z:ℝ)= 64*h*log 2 := by simp [Z,cutoff,Real.log_pow]
  have zn : (2:ℝ)^h ≤ (2^h:ℕ)+1 := by push_cast;linarith
  have lower := Real.log_le_log (by positivity) zn
  rw [Real.log_pow] at lower
  have low : h/2 ≤ log ((2^h:ℕ)+1:ℝ) := by
    nlinarith only [lower,mul_le_mul_of_nonneg_left (show 1/2≤Real.log 2 by linarith only [Real.log_two_gt_d9]) (Nat.cast_nonneg (α:=ℝ) h)]
  have nonneg : 0 ≤ log h := Real.log_nonneg (by exact_mod_cast (show 1≤h by omega))
  have aux : 0 ≤ averageConstant := (Real.exp_pos _).le
  have W : (h:ℝ)^2*S ≤ 4800*averageConstant*Z*(1+log h) := by
    change (S:ℝ)* _ ≤ 600*averageConstant*(Z:ℝ)*(1+log ((h^2:ℕ):ℝ)) at count
    rw [show ((h^2:ℕ):ℝ)=(h:ℝ)^2 by norm_cast,Real.log_pow] at count
    norm_num only [Nat.cast_ofNat] at count
    have a := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0≤(h:ℝ)/2) low 2)
      (Nat.cast_nonneg (α:=ℝ) S)
    nlinarith only [a,count,mul_nonneg aux (Nat.cast_nonneg (α:=ℝ) Z)]
  have bound := shiftedMultiple_log Z T (h^2) hZ
  change _ ≤ ((T:ℝ)+S)*_ at bound
  rw [lc] at bound
  have logM : log (returnPeriod h) = log 120 + 2*log (shiftedMultiple Z T (h^2)) := by
    have hp : (0:ℝ)<shiftedMultiple Z T (h^2) := by exact_mod_cast shiftedMultiple_pos Z T (h^2)
    simp [returnPeriod,Nat.cast_mul,Nat.cast_pow,Real.log_mul (by norm_num : (120:ℝ)≠0)
      (pow_ne_zero 2 hp.ne'),Real.log_pow,Z,T]
  rw [logM]
  have logsmall : Real.log 120 ≤ 120 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hzbig : (h:ℝ) ≤ Z := by
    exact_mod_cast ((show h≤h^2 by nlinarith).trans cap)
  have h₁ := mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α:=ℝ) h)
  have bl : ((T:ℝ)+S)*(h:ℝ)^2*log 2 ≤ ((T:ℝ)+S)*(h:ℝ)^2 :=
    mul_le_of_le_one_right (by positivity) (by linarith only [Real.log_two_lt_d9])
  have h₂ := mul_le_mul_of_nonneg_left logsmall (Nat.cast_nonneg (α:=ℝ) h)
  unfold periodConstant
  change _ ≤ 1000000*(1+averageConstant)*(Z:ℝ)*(1+log h)
  nlinarith only [h₁,bl,h₂,hzbig,W,R,mul_nonneg (Nat.cast_nonneg (α:=ℝ) Z) nonneg,
    mul_nonneg aux (Nat.cast_nonneg (α:=ℝ) Z),mul_nonneg (mul_nonneg aux (Nat.cast_nonneg (α:=ℝ) Z)) nonneg]

#print axioms returnPeriod_periodic
#print axioms returnPeriod_rough
#print axioms returnPeriod_log
end Arxiv.«2211.10788».RoughReturns
