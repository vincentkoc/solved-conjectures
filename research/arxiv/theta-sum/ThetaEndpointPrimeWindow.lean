import ThetaSquarefreeEndpoint
import ThetaPrimeRowSharpness

/-! Choose primes of the right size for the squarefree endpoint construction. -/
namespace Arxiv.«2501.03234».ThetaEndpointPrimeWindow
open Filter Real ThetaSquarefreeEndpoint ThetaPrimorialPrimeRows
noncomputable section

def length (a : ℕ) := (radius a)^2
def padded (a : ℕ) := modulus (carrier a) (length a)*2^((side a)^2)

/-- The eventual exponent ten follows from the published least-prime bound. -/
def TenthPowerOne := ∀ᶠ m : ℕ in atTop,∃ p : ℕ,p.Prime ∧ p ≡ 1 [MOD m] ∧ p ≤ m^10

theorem sizes : ∀ᶠ a : ℕ in atTop, 1 ≤ log (length a:ℝ) ∧
    8*log (length a:ℝ) ≤ side a ∧ (side a:ℝ)≤64*log (length a:ℝ) := by
  filter_upwards [eventually_ge_atTop (1:ℕ),ThetaHorizontalShellDecay.absorb
    (K:=32) (δ:=1) (by norm_num) (by norm_num) 1] with a ha hfit
  let t := steps a
  let U := side a
  have ht : 0 < t := Nat.two_pow_pos _
  have ht' : (t:ℝ)=(2:ℝ)^a := by simp [t,steps]
  have hU : (U:ℝ)=32*((a:ℝ)+1)*t := by simp [U,side,t]
  have hA : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hT : (1:ℝ) ≤ t := by exact_mod_cast ht
  have H : (t:ℝ) ≤ U := by rw [hU];nlinarith only [hT,mul_nonneg (Nat.cast_nonneg (α:=ℝ) a) (Nat.cast_nonneg (α:=ℝ) t)]
  have hU₂ : (U:ℝ)≤(t:ℝ)^2 := by
    rw [rpow_one,pow_one,←ht'] at hfit
    rw [hU];nlinarith only [mul_le_mul_of_nonneg_right hfit (Nat.cast_nonneg (α:=ℝ) t)]
  have htR : (0:ℝ) < t := by exact_mod_cast ht
  have hUR := htR.trans_le H
  have e : log (length a:ℝ)=2*(t:ℝ)*log U := by simp [length,radius,U,t,log_pow];ring
  have hhi := log_le_log hUR hU₂
  rw [log_pow,ht',log_pow] at hhi
  have hlo := log_le_log htR H
  rw [ht',log_pow] at hlo
  have hlow : (a:ℝ)/2 ≤ log U := by nlinarith only [hlo,mul_le_mul_of_nonneg_left log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) a)]
  have hhigh : log U≤2*(a:ℝ) := by
    push_cast at hhi
    nlinarith only [hhi,mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α:=ℝ) a),Nat.cast_nonneg (α:=ℝ) a]
  rw [e]
  change 1≤_ ∧ _≤(U:ℝ) ∧ (U:ℝ)≤_
  have h₁ := mul_le_mul_of_nonneg_right hlow htR.le
  have h₂ := mul_le_mul_of_nonneg_right hhigh htR.le
  have h₃ := mul_le_mul_of_nonneg_right hA htR.le
  constructor
  · nlinarith only [h₁,h₃,hT]
  constructor
  · conv_rhs => rw [hU]
    nlinarith only [h₂,htR]
  · conv_lhs => rw [hU]
    nlinarith only [h₁,h₃]

theorem select_prime (hL : TenthPowerOne) : ∀ᶠ a : ℕ in atTop,∃ p : ℕ,
    p.Prime ∧ p ≡ 1 [MOD modulus (carrier a) (length a)] ∧ p%8=1 ∧
    (length a)^2 < p ∧ 32*(log (length a:ℝ))^2 ≤ log p ∧ log p≤131072*(log (length a:ℝ))^2 := by
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.mp hL
  filter_upwards [sizes,eventually_ge_atTop m₀] with a hh ha
  let n := carrier a
  let R := length a
  let y := (side a)^2
  let m := padded a
  have hT : 0 < steps a := Nat.two_pow_pos _
  have hU : steps a ≤ side a := by unfold side;nlinarith only [Nat.mul_le_mul_right (steps a) (show 1≤32*(a+1) by omega)]
  have hR : 0 < R := by dsimp [R,length,radius,side,steps];positivity
  have hn : 0 < n := primorial_pos _
  have hD : modulus n R∣m := dvd_mul_right ..
  have h₂ : 2^y∣m := dvd_mul_left ..
  have hm : 0 < m := by change 0 < 8*n*R^2*2^y;positivity
  have hge : m₀ ≤ m := by
    have hu : a ≤ side a := (Nat.lt_two_pow_self (n:=a)).le.trans hU
    have hy : side a ≤ y := Nat.le_self_pow (by decide : 2≠0) _
    exact (((ha.trans hu).trans hy).trans (Nat.lt_two_pow_self (n:=y)).le).trans (Nat.le_of_dvd hm h₂)
  obtain ⟨p,hp,hc,hmax⟩ := hm₀ m hge
  have hclass := Nat.ModEq.of_dvd hD hc
  obtain ⟨h8,hsq⟩ := congruence hp hclass
  refine ⟨p,hp,hclass,h8,hsq,?_,?_⟩
  · have hd := (Nat.modEq_iff_dvd' hp.one_le).mp hc.symm
    have hw := Nat.le_of_dvd (show 0 < p-1 by have := hp.two_le;omega) (h₂.trans hd)
    have hz : (2:ℝ)^y ≤ p := by exact_mod_cast (show 2^y ≤ p by omega)
    have H := log_le_log (by positivity : (0:ℝ)<2^y) hz
    rw [log_pow,show (y:ℝ)=(side a:ℝ)^2 by simp [y]] at H
    obtain ⟨hx,hl,_⟩ := hh
    nlinarith only [H,pow_le_pow_left₀ (show 0≤8*log (length a:ℝ) by linarith) hl 2,
      mul_le_mul_of_nonneg_right log_two_gt_d9.le (sq_nonneg (side a:ℝ)),sq_nonneg (side a:ℝ)]
  · have hm' : (p:ℝ)≤(m:ℝ)^10 := by exact_mod_cast hmax
    have H := log_le_log (by exact_mod_cast hp.pos : (0:ℝ) < p) hm'
    rw [log_pow] at H
    have he : log (m:ℝ)=log 8+log (n:ℝ)+2*log (R:ℝ)+(y:ℝ)*log 2 := by
      have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
      have hR' : (R:ℝ)≠0 := by exact_mod_cast hR.ne'
      change log ((8*n*R^2*2^y:ℕ):ℝ)=_
      push_cast
      rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
        log_mul (by norm_num) hn',log_pow,log_pow,Nat.cast_ofNat]
    have hn4 : (n:ℝ)≤(4:ℝ)^y := by exact_mod_cast primorial_le_four_pow y
    have hlogn := log_le_log (by exact_mod_cast hn : (0:ℝ) < n) hn4
    rw [log_pow] at hlogn
    have h4 : log 4≤2 := by rw [show (4:ℝ)=2^2 by norm_num,log_pow];norm_num;linarith only [log_two_lt_d9]
    have h8' : log 8≤3 := by rw [show (8:ℝ)=2^3 by norm_num,log_pow];norm_num;linarith only [log_two_lt_d9]
    obtain ⟨hx,_,hu⟩ := hh
    change 1 ≤ log (R:ℝ) at hx
    change (side a:ℝ)≤64*log (R:ℝ) at hu
    have hy : (y:ℝ)=(side a:ℝ)^2 := by simp [y]
    have h₂' : log 2≤1 := by linarith only [log_two_lt_d9]
    rw [he] at H
    change log p≤131072*log (R:ℝ)^2
    push_cast at H
    nlinarith only [H,hlogn,h8',mul_le_mul_of_nonneg_left h₂' (Nat.cast_nonneg (α:=ℝ) y),
      mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg (α:=ℝ) y),hy,
      pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) (side a)) hu 2,
      mul_le_mul_of_nonneg_right hx (show 0 ≤ log (R:ℝ) by linarith),hx]

#print axioms sizes
#print axioms select_prime
end
end Arxiv.«2501.03234».ThetaEndpointPrimeWindow
