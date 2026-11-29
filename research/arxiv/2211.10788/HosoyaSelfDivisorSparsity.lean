import HosoyaSelfDivisorDyadicCount
import CunninghamSingularSeriesGrowth

/-! A uniform stretched-exponential upper bound for self-dividing indices and the stronger large-factor exception. -/
namespace Arxiv.«2211.10788».SelfDivisorCounts
open Finset Real Filter IndexDivisors
open scoped Topology
noncomputable section

private theorem euler_absorbed : ∀ᶠ k : ℕ in atTop,
    (smoothEuler (2^(2*k)))^8 ≤ (2:ℝ)^k := by
  obtain ⟨Z,hz⟩ := eventually_atTop.mp CunninghamChain.prime_euler_product_log_bounds
  let C := 4*exp 4*log 2
  have cp : 0<C := by dsimp [C];positivity
  have lim := tendsto_pow_const_div_const_pow_of_one_lt 8 (by norm_num : (1:ℝ)<2)
  have small := lim.eventually_lt_const (by positivity : (0:ℝ)<1/(C^8))
  filter_upwards [eventually_ge_atTop Z,small] with k big decay
  have kk := k.lt_two_pow_self
  have powers : 2^k ≤ 2^(2*k) := Nat.pow_le_pow_right (by decide) (by omega)
  have eu := (hz (2^(2*k)) (by omega)).2
  change smoothEuler (2^(2*k)) ≤ _ at eu
  push_cast at eu
  rw [log_pow] at eu
  push_cast at eu
  have bound : smoothEuler (2^(2*k)) ≤ C*k := by dsimp [C];linarith only [eu]
  have en : 0 ≤ smoothEuler (2^(2*k)) := by
    apply prod_nonneg
    intro q hq
    have p := Nat.prime_of_mem_primesLE hq
    apply inv_nonneg.mpr
    have hi : (1:ℝ) ≤ q := by exact_mod_cast p.one_le
    exact sub_nonneg.mpr ((div_le_one (by exact_mod_cast p.pos)).mpr hi)
  have pow := pow_le_pow_left₀ en bound 8
  change (k:ℝ)^8/2^k<1/C^8 at decay
  have dc := (div_lt_div_iff₀ (by positivity) (by positivity)).mp decay
  rw [mul_pow] at pow
  nlinarith only [pow,dc]

theorem exceptional_count_bound : ∀ᶠ k : ℕ in atTop, ∀ X : ℕ, 2^((2*k)*(2*k)) ≤ X →
    ((exceptionalIndices (2^(2*k)) X).card:ℝ) ≤ 8*X/2^k := by
  filter_upwards [eventually_ge_atTop 6,euler_absorbed] with k base euler X large
  have raw := count_exceptional_dyadic base large
  have pos : (0:ℝ)<2^k := by positivity
  have xlarge : (8:ℝ)*(2^k)^3 ≤ X := by
    have ex : 3+3*k ≤ (2*k)*(2*k) := by nlinarith
    have h := (Nat.pow_le_pow_right (by decide : 0<2) ex).trans large
    rw [pow_add,pow_mul (2:ℕ) 3 k] at h
    have eq : (2^3:ℕ)^k=(2^k)^3 := by rw [←pow_mul,←pow_mul,Nat.mul_comm 3 k]
    rw [eq] at h
    exact_mod_cast h
  have eq : (2:ℝ)^(2*k)=(2^k)^2 := by rw [←pow_mul,Nat.mul_comm]
  have cost : 8*((2:ℝ)^k)^2 ≤ X/2^k := by rw [le_div_iff₀ pos];nlinarith only [xlarge]
  have unit : (1:ℝ) ≤ X/2^k := by
    apply le_trans _ cost
    have h : (1:ℝ) ≤ 2^k := one_le_pow₀ (by norm_num)
    nlinarith only [h,sq_nonneg ((2:ℝ)^k-1)]
  have savings : (X:ℝ)/2^(2*k)*(smoothEuler (2^(2*k)))^8 ≤ X/2^k := by
    apply (mul_le_mul_of_nonneg_left euler (by positivity : 0≤(X:ℝ)/2^(2*k))).trans_eq
    rw [eq];field_simp
  calc _ ≤ _ := raw
       _ ≤ 8*X/2^k := by
         have xn : 0 ≤ (X:ℝ)/2^k := by positivity
         linarith only [savings,cost,unit,xn,show 13*(X:ℝ)/(6*2^k)=(13/6)*(X/2^k) by ring,
           show 8*(X:ℝ)/2^k=8*(X/2^k) by ring]

def selfIndices (X : ℕ) := (Icc 1 X).filter fun n => n∣lucasFibonacciSum n

theorem self_count_bound : ∀ᶠ k : ℕ in atTop, ∀ X : ℕ, 2^((2*k)*(2*k)) ≤ X →
    ((selfIndices X).card:ℝ) ≤ 8*X/2^k := by
  filter_upwards [exceptional_count_bound] with k bound X large
  apply le_trans _ (bound X large)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨small,self⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨small,fun p hp _ => (Nat.dvd_of_mem_primeFactors hp).trans self⟩

#print axioms exceptional_count_bound
#print axioms self_count_bound
end
end Arxiv.«2211.10788».SelfDivisorCounts
