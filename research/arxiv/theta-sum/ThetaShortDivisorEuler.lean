import ThetaHorizontalShellDecay
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! Rankin's upper bound for divisors of bounded size in an individual integer. -/
namespace Arxiv.«2501.03234».ThetaShortDivisorEuler
open Finset Real ArithmeticFunction
open scoped ArithmeticFunction.zeta
noncomputable section

def weight {σ : ℝ} (hσ : 0<σ) : ArithmeticFunction ℝ where
  toFun n := (n:ℝ)^(-σ)
  map_zero' := by simp [Real.zero_rpow (neg_ne_zero.mpr hσ.ne')]

theorem multiplicative {σ : ℝ} (hσ : 0<σ) : IsMultiplicative (weight hσ) := by
  constructor
  · change ((1:ℕ):ℝ)^(-σ)=1
    simp
  · intro m n _
    change ((m*n:ℕ):ℝ)^(-σ)=(m:ℝ)^(-σ)*(n:ℝ)^(-σ)
    rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)]

def divisorsTo (n R : ℕ) := n.divisors.filter (·≤R)

theorem rankin {n R : ℕ} (hR : 0<R) {σ : ℝ} (hσ : 0<σ) :
    ((divisorsTo n R).card:ℝ)≤(R:ℝ)^σ*∑ d∈n.divisors,(d:ℝ)^(-σ) := by
  classical
  have hr : (0:ℝ)<R := by exact_mod_cast hR
  calc
    _ = ∑ _d∈divisorsTo n R,(1:ℝ) := by simp
    _ ≤ ∑ d∈divisorsTo n R,(R:ℝ)^σ*(d:ℝ)^(-σ) := by
      apply sum_le_sum
      intro d hd
      obtain ⟨hm,h⟩ := mem_filter.mp hd
      have hp : (0:ℝ)<d := by exact_mod_cast Nat.pos_of_mem_divisors hm
      rw [Real.rpow_neg hp.le,←div_eq_mul_inv]
      apply (le_div_iff₀ (rpow_pos_of_pos hp _)).mpr
      simpa only [one_mul] using Real.rpow_le_rpow hp.le (by exact_mod_cast h) hσ.le
    _ ≤ ∑ d∈n.divisors,(R:ℝ)^σ*(d:ℝ)^(-σ) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros;positivity)
    _ = _ := (mul_sum ..).symm

theorem euler {n : ℕ} (hn : 0<n) {σ : ℝ} (hσ : 0<σ) :
    (∑ d∈n.divisors,(d:ℝ)^(-σ))≤
      exp ((1/(1-(2:ℝ)^(-σ)))*∑ p∈n.primeFactors,(p:ℝ)^(-σ)) := by
  let F : ArithmeticFunction ℝ := weight hσ * ζ
  have hm : IsMultiplicative F := (multiplicative hσ).mul isMultiplicative_zeta.natCast
  have he (a : ℕ) : F a=∑ d∈a.divisors,(d:ℝ)^(-σ) := coe_mul_zeta_apply
  let r := (2:ℝ)^(-σ)
  have hr : r<1 := by
    rw [show (1:ℝ)=(2:ℝ)^((0:ℝ)) by simp]
    exact rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  let C := 1/(1-r)
  have H (p a : ℕ) (hp : p.Prime) : F (p^a)≤exp (C*(p:ℝ)^(-σ)) := by
    let v := (p:ℝ)^(-σ)
    have hv : 0≤v := by dsimp [v];positivity
    have hvr : v≤r := Real.rpow_le_rpow_of_nonpos (by norm_num) (by exact_mod_cast hp.two_le) (by linarith)
    have hv' := hvr.trans_lt hr
    rw [he,Nat.sum_divisors_prime_pow hp]
    simp only [Nat.cast_pow]
    have eq (i : ℕ) : ((p:ℝ)^i)^(-σ)=v^i := by
      rw [←Real.rpow_natCast,←Real.rpow_mul (by positivity),mul_comm _ (-σ),Real.rpow_mul (by positivity),Real.rpow_natCast]
    simp_rw [eq]
    have hsum := (summable_geometric_of_lt_one hv hv').sum_le_tsum (range (a+1)) (fun i _ => pow_nonneg hv i)
    rw [tsum_geometric_of_lt_one hv hv'] at hsum
    apply hsum.trans
    apply le_trans _ (Real.add_one_le_exp _)
    change (1-v)⁻¹≤1/(1-r)*v+1
    have hv₀ : 0<1-v := by linarith
    have hr₀ : 0<1-r := by linarith
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right hvr hv]
  rw [←he,hm.multiplicative_factorization _ hn.ne',mul_sum,Real.exp_sum]
  apply prod_le_prod (fun p _ => by rw [he];positivity) (fun p h => H p _ (Nat.prime_of_mem_primeFactors (by simpa using h)))

#print axioms rankin
#print axioms euler
end
end Arxiv.«2501.03234».ThetaShortDivisorEuler
