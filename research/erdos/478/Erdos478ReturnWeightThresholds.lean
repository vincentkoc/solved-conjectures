import Erdos478ReturnCapacityPrefixes
import Erdos478ReturnGeneratingFunction
import Mathlib.Analysis.PSeries

/-! Critical exponents for inverse-power return weights and the geometric extremal envelope. -/
namespace Erdos478.ReturnSpectrum
open Finset Filter Topology
noncomputable section

def powerWeight (s : ℝ) (k : ℕ) : ℝ := (k:ℝ)^(-s)

theorem power_nonneg (s : ℝ) (k : ℕ) : 0≤powerWeight s k := Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem capacity_power {s : ℝ} {k : ℕ} (hk : 2≤k) :
    capacity (powerWeight s) k=(k:ℝ)^(1-s) := by
  rw [capacity,if_pos hk,powerWeight]
  have h : (0:ℝ)<k := Nat.cast_pos.mpr (by omega)
  calc _ = (k:ℝ)^(-s)*(k:ℝ)^(1:ℝ) := by rw [Real.rpow_one]
       _ = _ := by rw [←Real.rpow_add h];ring_nf

theorem power_threshold (s : ℝ) : Summable (capacity (powerWeight s)) ↔ 2<s := by
  have h : capacity (powerWeight s) =ᶠ[cofinite] (fun k : ℕ => (k:ℝ)^(1-s)) := by
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop 2] with k hk
    exact capacity_power hk
  rw [summable_congr_cofinite h,Real.summable_nat_rpow]
  constructor <;> intro j <;> linarith

theorem geometric_capacity {z : ℝ} (hz : |z|<1) :
    HasSum (capacity (fun k => z^k)) (z^2*(2-z)/(1-z)^2) := by
  have norm : ‖z‖<1 := by simpa only [Real.norm_eq_abs] using hz
  have full := hasSum_coe_mul_geometric_of_norm_lt_one norm
  have spike : HasSum (fun n : ℕ => if n=1 then z else 0) z := hasSum_ite_eq 1 z
  have h := full.sub spike
  have same (k : ℕ) : (k:ℝ)*z^k-(if k=1 then z else 0)=capacity (fun n => z^n) k := by
    by_cases lo : 2≤k
    · simp [capacity,lo,show k≠1 by omega,mul_comm]
    · interval_cases k <;> norm_num [capacity]
  have zz : 1-z≠0 := by have := (abs_lt.mp hz).2;linarith
  have alg : z/(1-z)^2-z=z^2*(2-z)/(1-z)^2 := by field_simp;ring
  rw [alg] at h
  exact h.congr_fun fun k => (same k).symm

#print axioms powerWeight
#print axioms power_nonneg
#print axioms capacity_power
#print axioms power_threshold
#print axioms geometric_capacity
end
end Erdos478.ReturnSpectrum
