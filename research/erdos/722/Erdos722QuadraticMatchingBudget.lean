import Erdos722QuadraticTowerCounts
import Erdos722MovingGapParameters

/-! # Quantitative matching, exposure and permutation costs on a quadratic tower -/
namespace Erdos722.BlockRefinements
open Finset Real
noncomputable section

theorem square_reserve (q : ℕ) (hq : 64≤q) :
    (q+1)/5≤2*(q/8) ∧ 5*(q/8)+q/4≤q+1 ∧ 5≤q/4 ∧ q^2≤128*((q/4-3).choose 2) := by
  refine ⟨by omega,by omega,by omega,?_⟩
  have low : q≤8*(q/4-4) := by omega
  have low' : q≤8*(q/4-3) := by omega
  have prod := Nat.mul_le_mul low low'
  have pair := Nat.descFactorial_eq_factorial_mul_choose (q/4-3) 2
  norm_num [Nat.factorial,Nat.descFactorial_succ] at pair
  have eq : (q/4-4)*(q/4-3)=2*(q/4-3).choose 2 := by simpa only [Nat.sub_sub] using pair
  calc q^2 ≤ (8*(q/4-4))*(8*(q/4-3)) := by simpa only [pow_two] using prod
       _ = 64*((q/4-4)*(q/4-3)) := by ring
       _ = _ := by rw [eq];ring

theorem square_colours (q : ℕ) (hq : 4≤q) : 2*(5*(q^2/12)+1)≤q^2 := by
  have big : 16≤q^2 := by simpa only [pow_two] using Nat.mul_le_mul hq hq
  omega

theorem square_perm_cost (d : ℕ) : ((4^d)^2+1).factorial≤2^((4*d+1)*((4^d)^2+1)) := by
  let v := (4^d)^2+1
  have power : (4^d)^2=2^(4*d) := by
    rw [show (4:ℕ)=2^2 by decide,←pow_mul,←pow_mul]
    congr 1
    ring
  have order : v≤2^(4*d+1) := by dsimp [v];rw [power,pow_succ];have := Nat.one_le_pow (4*d) 2 (by decide);omega
  calc v.factorial≤v^v := Nat.factorial_le_pow v
       _ ≤ (2^(4*d+1))^v := Nat.pow_le_pow_left order _
       _ = _ := by rw [←pow_mul]

/-- Uniform exponential cost of the matching moment in the quadratic tower. -/
theorem square_moment_cost {q : ℕ} (hq : 64≤q) :
    (1+1/(((q/4-3).choose 2:ℕ):ℝ))^((q/8)*(q*(q^2+1)))≤(2:ℝ)^(64*q^2) := by
  let D := (q/4-3).choose 2
  have posD : 0<D := Nat.choose_pos (by omega)
  have pd : (0:ℝ)<D := by exact_mod_cast posD
  have Dlow : (q:ℝ)^2≤128*D := by exact_mod_cast (square_reserve q hq).2.2.2
  have posq : (0:ℝ)<q := by exact_mod_cast (by omega : 0<q)
  have one : (1:ℝ)≤q^2 := by exact_mod_cast (Nat.one_le_pow 2 q (by omega))
  have boundU : ((q/8:ℕ):ℝ)≤(q:ℝ)/8 := by exact Nat.cast_div_le
  have J : (q:ℝ)*(q^2+1)≤2*q^3 := by
    have en := mul_le_mul_of_nonneg_left one posq.le
    linarith only [en]
  have denom : (0:ℝ)<1+1/D := by positivity
  have logBound : log (1+1/(D:ℝ))≤1/D := by linarith only [log_le_sub_one_of_pos denom]
  have prod := mul_le_mul boundU J (by positivity : 0≤(q:ℝ)*(q^2+1)) (by positivity : 0≤(q:ℝ)/8)
  have cap : ((q/8:ℕ):ℝ)*((q:ℝ)*(q^2+1))≤32*(q:ℝ)^2*D := by
    have d := mul_le_mul_of_nonneg_left Dlow (by positivity : (0:ℝ)≤(q:ℝ)^2/4)
    linarith only [prod,d]
  apply log_le_log_iff (pow_pos denom _) (by positivity) |>.mp
  rw [log_pow,log_pow]
  push_cast
  have scaled := mul_le_mul_of_nonneg_left logBound (by positivity : 0≤((q/8:ℕ):ℝ)*((q:ℝ)*(q^2+1)))
  have fee : ((q/8:ℕ):ℝ)*((q:ℝ)*(q^2+1))*(1/D)≤32*(q:ℝ)^2 := by
    rw [one_div,←div_eq_mul_inv]
    exact (div_le_iff₀ pd).mpr cap
  have half : (1/2:ℝ)≤log 2 := by
    have h := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<2)
    norm_num at h ⊢
    linarith
  have room := mul_le_mul_of_nonneg_left half (by positivity : (0:ℝ)≤64*(q:ℝ)^2)
  dsimp only [D] at scaled fee
  linarith only [scaled,fee,room]

#print axioms square_reserve
#print axioms square_perm_cost
#print axioms square_moment_cost
end
end Erdos722.BlockRefinements
