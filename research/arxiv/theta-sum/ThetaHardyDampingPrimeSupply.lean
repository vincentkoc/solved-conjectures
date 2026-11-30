import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! An elementary supply of primes in a fixed-ratio interval for independent translations. -/
noncomputable section
open Finset Filter Real
namespace Arxiv.«2501.03234».ThetaHardyDampingPrimeSupply

def band (x : ℕ) := (Nat.primesLE (8*x)).filter (x<·)

lemma log_bound {c : ℝ} (hc : 0<c) :
    ∀ᶠ x : ℕ in atTop, log (x:ℝ)≤c*sqrt (x:ℝ) := by
  have H := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).bound hc)
  filter_upwards [H] with x hx
  apply (le_abs_self _).trans
  simpa only [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg x) _),sqrt_eq_rpow] using hx

lemma theta_lower : ∀ᶠ n : ℕ in atTop, log 2/2*(n:ℝ)≤Chebyshev.theta n := by
  have pos : 0<log 2 := log_pos (by norm_num)
  filter_upwards [log_bound (c:=log 2/8) (by positivity),eventually_ge_atTop (8:ℕ)] with n h hn
  have n8 : 8≤(n:ℝ) := by exact_mod_cast hn
  have npos : 0<(n:ℝ) := by linarith
  have sq : sqrt (n:ℝ)≤(n:ℝ) := (Real.sqrt_le_iff).mpr ⟨npos.le,by nlinarith only [n8,sq_nonneg ((n:ℝ)-4)]⟩
  have a : log ((n:ℝ)+1)≤log 2+log n := by
    rw [←Real.log_mul (by norm_num : (2:ℝ)≠0) npos.ne']
    apply log_le_log (by positivity) (by linarith)
  have H := Chebyshev.theta_ge n
  have b := mul_le_mul_of_nonneg_left h (sqrt_nonneg (n:ℝ))
  have e := Real.sq_sqrt npos.le
  nlinarith only [H,a,b,h,sq,e,mul_le_mul_of_nonneg_left sq pos.le,mul_le_mul_of_nonneg_left n8 pos.le,
    show sqrt (n:ℝ)*(log 2/8*sqrt n)=log 2/8*n by nlinarith only [congrArg (fun v : ℝ => log 2/8*v) e]]

lemma separate (x : ℕ) : Chebyshev.theta (8*x:ℕ)≤Chebyshev.theta x+
    ((band x).card:ℝ)*log ((8*x:ℕ):ℝ) := by
  have split : Nat.primesLE (8*x)=Nat.primesLE x ∪ band x := by
    ext p
    simp only [band,mem_union,mem_filter,Nat.mem_primesLE]
    constructor
    · rintro ⟨h,pr⟩
      by_cases H : p≤x
      · exact Or.inl ⟨H,pr⟩
      · exact Or.inr ⟨⟨h,pr⟩,by omega⟩
    · rintro (⟨a,b⟩|⟨a,_⟩)
      · exact ⟨by omega,b⟩
      · exact a
  have dis : Disjoint (Nat.primesLE x) (band x) := by
    apply disjoint_left.mpr
    intro p hp hq
    exact (mem_filter.mp hq).2.not_ge (Nat.mem_primesLE.mp hp).1
  rw [Chebyshev.theta_eq_sum_primesLE_log,Chebyshev.theta_eq_sum_primesLE_log,split,sum_union dis]
  apply add_le_add_right
  apply (sum_le_sum (g:=fun _ => log ((8*x:ℕ):ℝ)) ?_).trans_eq
  · simp
  · intro p ph
    have mem := Nat.mem_primesLE.mp (mem_filter.mp ph).1
    exact log_le_log (by exact_mod_cast mem.2.pos) (by exact_mod_cast mem.1)

theorem many : ∀ᶠ x : ℕ in atTop, log 2*sqrt (x:ℝ)≤((band x).card:ℝ) := by
  have ht : Tendsto (fun x : ℕ => 8*x) atTop atTop := tendsto_atTop_mono (fun x => by change x≤8*x;omega) tendsto_id
  have S := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually theta_lower,log_bound zero_lt_one,S.eventually_ge_atTop (log 8),
    eventually_ge_atTop (1:ℕ)] with x low lg eight hx
  have pos : 0<(x:ℝ) := by exact_mod_cast hx
  change log 8≤ sqrt (x:ℝ) at eight
  have upper := Chebyshev.theta_le_log4_mul_x pos.le
  rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow] at upper
  have delta := separate x
  have LL : log ((8*x:ℕ):ℝ)≤2*sqrt (x:ℝ) := by
    rw [Nat.cast_mul,Nat.cast_ofNat,Real.log_mul (by norm_num) pos.ne']
    linarith
  have M := mul_le_mul_of_nonneg_left LL (Nat.cast_nonneg ((band x).card) (α:=ℝ))
  push_cast at low delta M upper
  have hprod : (log 2*sqrt (x:ℝ))*sqrt (x:ℝ)≤((band x).card:ℝ)*sqrt (x:ℝ) := by
    rw [mul_assoc,←sq,Real.sq_sqrt pos.le]
    linarith only [low,upper,delta,M]
  exact (le_of_mul_le_mul_right hprod (sqrt_pos.mpr pos))

#print axioms many
end Arxiv.«2501.03234».ThetaHardyDampingPrimeSupply
