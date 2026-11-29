import Green53MedianBlockingRate
import Green53PhysicalCosetDimensions
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Two dimension thresholds for arbitrarily many bases -/

open scoped Pointwise

open Finset Filter Topology Green53BasisHoles Green53ExactMedianCaps
namespace Green53MedianAffineBlocking
open scoped Classical

theorem scale_rate {K d : ℕ} (many : 2^d*(d+1)≤K) : loss_rate K d≤1/2 := by
  let M : ℕ := 2^d
  have hm : 0<(M:ℝ) := by dsimp [M]; positivity
  have one : (1:ℝ)≤M := by exact_mod_cast (Nat.one_le_two_pow (n:=d))
  let x : ℝ := (M-1)/M
  have hx : 0≤x := div_nonneg (sub_nonneg.mpr one) hm.le
  have hx' : x≤1 := (div_le_one hm).mpr (by linarith)
  have ex : x≤Real.exp (-1/(M:ℝ)) := by
    have eqn : x=(-1/(M:ℝ))+1 := by dsimp [x]; field_simp; ring
    rw [eqn]
    exact Real.add_one_le_exp _
  have half : x^M≤(1/2:ℝ) := by
    calc
      x^M ≤ Real.exp (-1/(M:ℝ))^M := pow_le_pow_left₀ hx ex _
      _ = Real.exp (-1) := by rw [←Real.exp_nat_mul]; congr 1; field_simp
      _ ≤ 1/2 := by
        rw [Real.exp_neg]
        have two : (2:ℝ)≤Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
        simpa [one_div] using inv_anti₀ (by norm_num : (0:ℝ)<2) two
  have decay : x^K≤(1/2:ℝ)^(d+1) := calc
    x^K ≤ x^(M*(d+1)) := pow_le_pow_of_le_one hx hx' many
    _ = (x^M)^(d+1) := pow_mul _ _ _
    _ ≤ _ := pow_le_pow_left₀ (pow_nonneg hx _) half _
  have rep : loss_rate K d=(M:ℝ)*x^K := by simp [loss_rate,x,M]
  rw [rep]
  apply (mul_le_mul_of_nonneg_left decay hm.le).trans_eq
  simp [M,pow_succ,div_pow]

theorem sparse_threshold {K n s : ℕ} (few : K<2^s-1) (len : s≤n) (size : (2^s-1)*s≤n) :
    K*(n+1)<(2^s-1)*(n-s+1)+1 := by
  let m := 2^s-1
  have big := Nat.mul_le_mul_right (n+1) (show K+1≤ m by exact few)
  rw [Nat.add_mul,one_mul] at big
  have split : m*(n-s+1)+m*s=m*(n+1) := by rw [←Nat.mul_add,show n-s+1+s=n+1 by omega]
  change m*s≤n at size
  change K*(n+1)< m*(n-s+1)+1
  omega

end Green53MedianAffineBlocking

#print axioms Green53MedianAffineBlocking.scale_rate
#print axioms Green53MedianAffineBlocking.sparse_threshold
