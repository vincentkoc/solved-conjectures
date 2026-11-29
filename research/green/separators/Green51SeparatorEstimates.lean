import Mathlib

/-! # Scalar estimates for ternary separators and finite covering budgets -/

namespace Green51Separator

/-- A ternary face restriction bounds the variance both by its nonzero mass
and by the two child variances plus the square of its zero mass. -/
theorem variance_step {a b z v : ℝ} (hb : 0 < b) (step : b^2 = a^2 + 2)
    (hz : 0 ≤ z) (mass : v ≤ 1-z) (children : v ≤ (a-1)*z + z^2) :
    v ≤ (b-1)*z := by
  by_cases large : 1 ≤ b*z
  · linarith
  have growth : 1 ≤ (b-a)*b := by nlinarith [sq_nonneg (b-a)]
  have hz' : z ≤ b-a := (mul_le_mul_iff_left₀ hb).mp (show z*b ≤ (b-a)*b by linarith)
  nlinarith [mul_le_mul_of_nonneg_right hz' hz]

/-- At a face-retention probability giving attenuation one third, the
zero-mass correction is uniform up to one half. -/
theorem attenuated_degree {z p m s : ℝ} (hz : 0 ≤ z) (small : z ≤ 1/2)
    (hp : 0 ≤ p) (hm : 0 ≤ m) (hs : 0 ≤ s) (scale : p*s ≤ Real.log 3)
    (gap : (1-z)*(2/3) ≤ z*(Real.sqrt (1+2*m*p)-1)) :
    s ≤ (9/2)*Real.log 3*m*z^2 := by
  have root := Real.sq_sqrt (show 0 ≤ 1+2*m*p by positivity)
  have compare : (2+z)/3 ≤ z*Real.sqrt (1+2*m*p) := by linarith
  have square := pow_le_pow_left₀ (by positivity : 0 ≤ (2+z)/3) compare 2
  rw [mul_pow,root] at square
  have unit : 1 ≤ (9/2)*m*z^2*p := by nlinarith [mul_nonneg hz (show 0 ≤ 1-2*z by linarith)]
  calc
    s = 1*s := (one_mul s).symm
    _ ≤ ((9/2)*m*z^2*p)*s := mul_le_mul_of_nonneg_right unit hs
    _ = ((9/2)*m*z^2)*(p*s) := by ring
    _ ≤ ((9/2)*m*z^2)*Real.log 3 := mul_le_mul_of_nonneg_left scale (by positivity)
    _ = _ := by ring
end Green51Separator
#print axioms Green51Separator.variance_step
#print axioms Green51Separator.attenuated_degree

open Finset
namespace Green51Separator

/-- Jensen's square-root estimate for a finite probability measure. -/
theorem mean_sqrt {ι : Type*} [Fintype ι] (w x : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hx : ∀ i, 0 ≤ x i) (total : ∑ i, w i = 1) :
    ∑ i, w i * Real.sqrt (x i) ≤ Real.sqrt (∑ i, w i*x i) := by
  have rep (i : ι) : w i * Real.sqrt (x i) =
      Real.sqrt (w i) * (Real.sqrt (w i) * Real.sqrt (x i)) := by
    rw [← mul_assoc, Real.mul_self_sqrt (hw i)]
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ
    (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (w i)*Real.sqrt (x i))
  simp only [←rep, mul_pow, Real.sq_sqrt (hw _),Real.sq_sqrt (hx _),total,one_mul] at h
  exact (Real.le_sqrt (by exact sum_nonneg fun i _ => mul_nonneg (hw i) (Real.sqrt_nonneg _))
    (by exact sum_nonneg fun i _ => mul_nonneg (hw i) (hx i))).mpr h

/-- The chosen face parameter gives exact attenuation one third at the first
possible Fourier degree and never samples more than log 3 coordinates per degree. -/
theorem one_third (s : ℕ) (hs : 0<s) :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ (1-p)^s = 1/3 ∧ p*s ≤ Real.log 3 := by
  have pos : (0:ℝ)<s := by exact_mod_cast hs
  let t := Real.log 3 / (s:ℝ)
  have nonneg : 0 ≤ t := div_nonneg (Real.log_nonneg (by norm_num)) pos.le
  have scale : t * (s:ℝ) = Real.log 3 := div_mul_cancel₀ _ pos.ne'
  refine ⟨1-Real.exp (-t), sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)), ?_, ?_, ?_⟩
  · linarith [Real.exp_pos (-t)]
  · rw [sub_sub_cancel, ←Real.exp_nat_mul]
    have arg : (s:ℝ) * -t = -Real.log 3 := by nlinarith
    rw [arg,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<3)]
    norm_num
  · have h : 1 - Real.exp (-t) ≤ t := by linarith [Real.add_one_le_exp (-t)]
    exact (mul_le_mul_of_nonneg_right h pos.le).trans_eq scale
end Green51Separator
#print axioms Green51Separator.mean_sqrt
#print axioms Green51Separator.one_third

namespace Green51Separator
open Finset

theorem binomial_window {n k : ℕ} (hn : 0<n) (hk : 0<k) :
    ∑ j ∈ range (k+1), (n.choose j:ℝ) ≤
      (n:ℝ)^k * (1/(k.factorial:ℝ)+(k:ℝ)/n) := by
  cases k with
  | zero => omega
  | succ t =>
    have one : (1:ℝ) ≤ n := by exact_mod_cast hn
    have small : ∑ j ∈ range (t+1), (n.choose j:ℝ) ≤ ((t+1:ℕ):ℝ)*(n:ℝ)^t := by
      calc _ ≤ ∑ _j ∈ range (t+1), (n:ℝ)^t := sum_le_sum (fun j hj => by
                have h : (n.choose j:ℝ) ≤ (n:ℝ)^j := by exact_mod_cast Nat.choose_le_pow n j
                exact h.trans (pow_le_pow_right₀ one (Nat.le_of_lt_succ (mem_range.mp hj))))
           _ = _ := by simp
    rw [sum_range_succ]
    refine (add_le_add small (Nat.choose_le_pow_div (α:=ℝ) (t+1) n)).trans_eq ?_
    have den : (n:ℝ) ≠ 0 := by positivity
    rw [mul_add,mul_one_div,mul_div_assoc',pow_succ]
    field_simp
    ring

theorem binomial_budget {n k : ℕ} (hn : 0<n) (hk : 0<k) {T : ℝ} (hT : 0≤T)
    (small : T^k * (1/(k.factorial:ℝ)+(k:ℝ)/n) < 1) :
    (T/n)^k * ∑ j ∈ range (k+1), (n.choose j:ℝ) < 1 := by
  have den : (n:ℝ) ≠ 0 := by positivity
  calc _ ≤ (T/n)^k * ((n:ℝ)^k*(1/(k.factorial:ℝ)+(k:ℝ)/n)) :=
           mul_le_mul_of_nonneg_left (binomial_window hn hk) (by positivity)
       _ = T^k * (1/(k.factorial:ℝ)+(k:ℝ)/n) := by
           rw [div_pow,←mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ den)]
       _ < _ := small

end Green51Separator
#print axioms Green51Separator.binomial_window
#print axioms Green51Separator.binomial_budget
