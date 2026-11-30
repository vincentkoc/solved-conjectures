import Green51UniformMatchingMoments
import Mathlib.Data.Nat.Choose.Bounds

/-! # A factorial tail for matching counts in a uniform subset -/

open scoped Pointwise

open Green51SlicePoissonHistogram
namespace Green51RootedSumsetInfluence

theorem falling_ratio {N s : ℕ} (sub : s≤N) (j : ℕ) :
    s.descFactorial j*N^j ≤ N.descFactorial j*s^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.descFactorial_succ,Nat.descFactorial_succ,pow_succ,pow_succ]
    have step : (s-j)*N ≤ (N-j)*s := by
      by_cases small : j≤ s
      · have big : j≤N := by omega
        nlinarith only [Nat.sub_add_cancel small,Nat.sub_add_cancel big,
          Nat.mul_le_mul_left j sub,congrArg (·*N) (Nat.sub_add_cancel small),
          congrArg (·*s) (Nat.sub_add_cancel big)]
      · simp [Nat.sub_eq_zero_of_le (by omega : s≤j)]
    nlinarith only [Nat.mul_le_mul ih step]

theorem choose_ratio {N s j : ℕ} (sub : s≤N) (small : j≤ s) (pos : 0<N) :
    (s.choose j:ℝ)/(N.choose j:ℝ) ≤ (s:ℝ)^j/(N:ℝ)^j := by
  have h := falling_ratio sub j
  rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.descFactorial_eq_factorial_mul_choose] at h
  have cmp : s.choose j*N^j ≤ N.choose j*s^j := Nat.le_of_mul_le_mul_left
    (by simpa only [Nat.mul_assoc] using h) (Nat.factorial_pos j)
  rw [div_le_div_iff₀ (by exact_mod_cast Nat.choose_pos (small.trans sub)) (by positivity)]
  exact_mod_cast (by simpa only [mul_comm] using cmp : s.choose j*N^j ≤ s^j*N.choose j)

theorem poisson_moment_bound {N s r : ℕ} (sub : s≤N) (small : 2*r≤ s) (pos : 0<N) :
    ((N/2).choose r:ℝ)*(s.choose (2*r):ℝ)/(N.choose (2*r):ℝ) ≤
      ((s:ℝ)^2/(2*N:ℝ))^r/(r.factorial:ℝ) := by
  have ratio := choose_ratio sub small pos
  have b := Nat.choose_le_pow_div (α:=ℝ) r (N/2)
  have half : ((N/2:ℕ):ℝ) ≤ (N:ℝ)/2 := by
    rw [le_div_iff₀ (by norm_num)]
    exact_mod_cast (Nat.div_mul_le_self N 2)
  have c := (pow_le_pow_left₀ (by positivity) half r)
  have b' := b.trans (div_le_div_of_nonneg_right c (by positivity))
  rw [mul_div_assoc]
  calc _ ≤ (((N:ℝ)/2)^r/(r.factorial:ℝ))*((s:ℝ)^(2*r)/(N:ℝ)^(2*r)) :=
             mul_le_mul b' ratio (by positivity) (by positivity)
       _ = _ := by
         have np : (N:ℝ) ≠ 0 := by exact_mod_cast pos.ne'
         rw [pow_mul,pow_mul]
         simp only [div_pow,mul_pow,←pow_mul]
         field_simp
         ring

theorem factorial_tail (K r : ℕ) :
    (2*K)^r ≤ (2*K)^(2*K)*r.factorial := by
  induction r with
  | zero =>
    cases K with
    | zero => simp
    | succ K => simp only [pow_zero,Nat.factorial_zero,mul_one];exact Nat.one_le_pow _ _ (by omega)
  | succ r ih =>
    by_cases small : r+1≤2*K
    · have a : (2*K)^(r+1) ≤ (2*K)^(2*K) :=
        Nat.pow_le_pow_right (by omega) small
      exact a.trans (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _))
    · rw [pow_succ,Nat.factorial_succ]
      nlinarith only [Nat.mul_le_mul ih (by omega : 2*K≤r+1)]

end Green51RootedSumsetInfluence

#print axioms Green51RootedSumsetInfluence.falling_ratio
#print axioms Green51RootedSumsetInfluence.choose_ratio
#print axioms Green51RootedSumsetInfluence.poisson_moment_bound
#print axioms Green51RootedSumsetInfluence.factorial_tail
