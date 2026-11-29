import Green53MedianBlockingRate

/-! # Every dependent quotient pair decays in the complementary phase -/

open scoped Pointwise

open Finset Green53MedianAffineBlocking
namespace Green53MedianQuotientThreshold

theorem power_chord {M x a : ℝ} (xpos : 1<x) (le : x≤M) (non : 0≤a) (K : ℕ)
    (endpoint : (1+a*(M-1))^K<M) : (1+a*(x-1))^K<x := by
  have id (z : ℝ) : (1+a*z)^K=1+z*(a*∑ j∈range K,(1+a*z)^j) := by
    clear endpoint
    induction K with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ,pow_succ,ih]
      ring
  have pos : 0<M-1 := by linarith
  have last : a*(∑ j∈range K,(1+a*(M-1))^j)<1 := by
    by_contra! h
    have gap := mul_le_mul_of_nonneg_left h pos.le
    rw [id (M-1)] at endpoint
    linarith
  have base : 1+a*(x-1)≤1+a*(M-1) := by nlinarith [mul_nonneg non (sub_nonneg.mpr le)]
  have posx : 0≤1+a*(x-1) := by nlinarith [mul_nonneg non (sub_nonneg.mpr xpos.le)]
  have small := mul_le_mul_of_nonneg_left (sum_le_sum (s:=range K) (fun j _ => pow_le_pow_left₀ posx base j)) non
  have strict := mul_lt_mul_of_pos_left (small.trans_lt last) (sub_pos.mpr xpos)
  rw [id (x-1)]
  linarith

theorem subspace_rate {K d : ℕ} (dim : 2≤d) (phase : 1<loss_rate K d)
    {h : ℝ} (hp : 1≤h) (proper : h<2^d) :
    (h/2^d)*(1+(2^d/h-1)/((2^d-1)^2))^K<1 := by
  let M : ℝ := 2^d
  have Mbig : 4≤M := by calc
    (4:ℝ) = 2^(2:ℕ) := by norm_num
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) dim
  have hp' : 0<h := by linarith
  have Mpos : 0<M := by linarith
  have Msub : 0<M-1 := by linarith
  have endpoint : (M/(M-1))^K<M := by
    change 1<M*((M-1)/M)^K at phase
    rw [div_pow,←mul_div_assoc,lt_div_iff₀ (pow_pos Mpos K),one_mul] at phase
    rw [div_pow,div_lt_iff₀ (pow_pos Msub K)]
    linarith
  have st : 1<M/h := (one_lt_div hp').mpr proper
  have atMost : M/h≤M := (div_le_iff₀ hp').mpr (by nlinarith only [hp,Mpos,mul_nonneg Mpos.le (sub_nonneg.mpr hp)])
  have calcEnd : 1+(1/(M-1)^2)*(M-1)=M/(M-1) := by field_simp; ring
  have bound := power_chord st atMost (by positivity : 0≤1/(M-1)^2) K (by rwa [calcEnd])
  change h/M*(1+(M/h-1)/(M-1)^2)^K<1
  have same : (M/h-1)/(M-1)^2=(1/(M-1)^2)*(M/h-1) := by ring
  rw [same]
  have step := mul_lt_mul_of_pos_left bound (div_pos hp' Mpos)
  simpa [div_mul_div_cancel₀,ne_of_gt hp',ne_of_gt Mpos] using step

end Green53MedianQuotientThreshold

#print axioms Green53MedianQuotientThreshold.power_chord
#print axioms Green53MedianQuotientThreshold.subspace_rate
