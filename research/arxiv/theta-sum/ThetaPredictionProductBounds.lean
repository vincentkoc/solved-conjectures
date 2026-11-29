import ThetaPredictionEulerFactors

/-! Truncation bounds for the Euler product of the optimal prediction constant. -/
namespace Arxiv.«2501.03234».ThetaPredictionProductBounds
open Finset Filter Topology Real ThetaPrimeDivisibleMass ThetaConductorFactorProduct
open ThetaPrimeConductorProduct ThetaPredictionEulerFactors ThetaOddPrimorialModel ThetaRamificationRatio
noncomputable section

def block (s : Finset OddPrime) := ∏ t∈s,factor t

theorem bounds (t : OddPrime) : 1 ≤ factor t ∧ factor t-1 ≤ 1/(t.val:ℝ)^2 := by
  have h : (3:ℝ) ≤ t.val := by exact_mod_cast t.property.2
  have a : 0 < (t.val:ℝ)^2 := by positivity
  have b : 0 < (t.val:ℝ)^2-1 := by nlinarith
  have c : 0 < ((t.val:ℝ)-1)^2 := by exact sq_pos_of_pos (by linarith)
  have R := ratio_bounds t
  have M := ThetaConductorLowerEnvelope.local_bounds t
  constructor
  · dsimp only [factor]
    linarith only [div_nonneg M.1 a.le,div_nonneg R.1.le (mul_pos a b).le]
  · have pre : 1/((t.val:ℝ)^2-1) ≤ 1/((t.val:ℝ)-1)^2 :=
      one_div_le_one_div_of_le c (by nlinarith)
    have l : ThetaPrimitiveConductorCount.factor t.val+1/((t.val:ℝ)^2-1) ≤ 1 := by
      unfold ThetaPrimitiveConductorCount.factor;linarith
    have Z := (mul_le_of_le_one_right R.1.le l).trans R.2
    have e : factor t-1=(ratio t*(ThetaPrimitiveConductorCount.factor t.val+1/((t.val:ℝ)^2-1)))/(t.val:ℝ)^2 := by
      unfold factor minimum;field_simp [a.ne',b.ne'];ring
    rw [e];exact div_le_div_of_nonneg_right Z a.le

theorem nonneg (s : Finset OddPrime) : 0 ≤ block s := prod_nonneg (fun t _ => zero_le_one.trans (bounds t).1)

theorem lower (s : Finset OddPrime) : block s ≤ constantSum/constant := by
  apply ge_of_tendsto (show Tendsto block atTop (𝓝 (constantSum/constant)) from ThetaPredictionEulerFactors.product)
  filter_upwards [eventually_ge_atTop s] with t ht
  exact prod_le_prod_of_subset_of_one_le ht (fun i _ => zero_le_one.trans (bounds i).1) (fun i _ _ => (bounds i).1)

theorem tail {Y : ℕ} (hY : 0 < Y) (s : Finset OddPrime) (h : ∀ t : OddPrime,t.val ≤ Y → t∈s) :
    constantSum/constant ≤ block s*exp (1/Y) := by
  apply le_of_tendsto (show Tendsto block atTop (𝓝 (constantSum/constant)) from ThetaPredictionEulerFactors.product)
  filter_upwards [eventually_ge_atTop s] with t ht
  let u := t\s
  have hu (j) (hj : j∈u) : Y<j.val := lt_of_not_ge (fun hn => (mem_sdiff.mp hj).2 (h j hn))
  have factorBound (j : OddPrime) : factor j ≤ exp (1/(j.val:ℝ)^2) := by
    have hb := (bounds j).2
    linarith only [Real.add_one_le_exp (1/(j.val:ℝ)^2),hb]
  have hprod : block u ≤ exp (1/Y) := by
    calc _ ≤ ∏ j∈u,exp (1/(j.val:ℝ)^2) := prod_le_prod (fun j _ => zero_le_one.trans (bounds j).1) (fun j _ => factorBound j)
         _ = exp (∑ j∈u,1/(j.val:ℝ)^2) := (Real.exp_sum _ _).symm
         _ ≤ _ := by
           apply Real.exp_le_exp.mpr
           have R := ThetaProductEnclosure.reciprocal hY u hu
           exact R
  have eq : block u*block s=block t := prod_sdiff ht
  rw [←eq,mul_comm]
  exact mul_le_mul_of_nonneg_left hprod (nonneg s)


theorem enclosure {Y : ℕ} (hY : 1 < Y) (s : Finset OddPrime) (h : ∀ t : OddPrime,t.val ≤ Y → t∈s) :
    block s ≤ constantSum/constant ∧ constantSum/constant ≤ block s*(Y/(Y-1):ℝ) := by
  have hp := Nat.one_lt_cast (α:=ℝ).mpr hY
  have hy : (0:ℝ) < Y := by linarith
  have A := Real.exp_bound_div_one_sub_of_interval (show 0 ≤ 1/(Y:ℝ) by positivity) ((div_lt_one hy).mpr hp)
  have eq : 1/(1-1/(Y:ℝ))=Y/(Y-1) := by field_simp
  rw [eq] at A
  exact ⟨lower s,(tail (by omega) s h).trans (mul_le_mul_of_nonneg_left A (nonneg s))⟩

#print axioms bounds
#print axioms enclosure
end
end Arxiv.«2501.03234».ThetaPredictionProductBounds
