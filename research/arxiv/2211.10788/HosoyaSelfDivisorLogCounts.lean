import HosoyaSelfDivisorSparsity

/-! All logarithmic savings in the count of self-dividing indices up to dyadic endpoints. -/
namespace Arxiv.«2211.10788».SelfDivisorCounts
open Finset Real Filter IndexDivisors
open scoped Topology
noncomputable section

private theorem poly_lt_two_pow (C a : ℕ) : ∀ᶠ k : ℕ in atTop,C*k^a ≤ 2^k := by
  have lim := tendsto_pow_const_div_const_pow_of_one_lt a (by norm_num : (1:ℝ)<2)
  filter_upwards [lim.eventually_lt_const (by positivity : (0:ℝ)<1/((C:ℝ)+1))] with k h
  have d := (div_lt_div_iff₀ (by positivity : (0:ℝ)<2^k) (by positivity : 0<(C:ℝ)+1)).mp h
  exact_mod_cast (show (C:ℝ)*k^a ≤ 2^k by nlinarith only [d,show (0:ℝ) ≤ (k:ℝ)^a by positivity])

theorem count_dyadic_log_power (a : ℕ) : ∀ᶠ j : ℕ in atTop,
    ((selfIndices (2^(j+1))).card:ℝ) ≤ 16*(2:ℝ)^j/(j+1)^a := by
  obtain ⟨K,hK⟩ := eventually_atTop.mp (self_count_bound.and (poly_lt_two_pow (25^a) (2*a)))
  filter_upwards [eventually_ge_atTop ((2*(K+1))^2)] with j lo
  let k := j.sqrt/2
  have lk : K ≤ k := by
    have := Nat.le_sqrt'.mpr lo
    dsimp [k];omega
  have one : 1 ≤ k := by
    have := Nat.le_sqrt'.mpr lo
    dsimp [k];omega
  have low : (2*k)*(2*k) ≤ j := (Nat.le_sqrt.mp (by dsimp [k];omega))
  have hi : j < (2*k+2)^2 := by apply Nat.sqrt_lt'.mp;dsimp [k];omega
  have quad : j+1 ≤ 25*k^2 := by nlinarith only [hi,one,Nat.mul_le_mul_left k one]
  have power : (j+1)^a ≤ 2^k := calc
    _ ≤ (25*k^2)^a := Nat.pow_le_pow_left quad a
    _ = 25^a*k^(2*a) := by rw [mul_pow,pow_mul]
    _ ≤ _ := (hK k lk).2
  have bound := (hK k lk).1 (2^(j+1)) (Nat.pow_le_pow_right (by decide) (by omega))
  push_cast at bound
  have val : 8*(2:ℝ)^(j+1)=16*2^j := by rw [pow_succ];ring
  rw [val] at bound
  apply bound.trans
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact_mod_cast power

#print axioms count_dyadic_log_power
end
end Arxiv.«2211.10788».SelfDivisorCounts
