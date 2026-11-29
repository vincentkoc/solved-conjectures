import Erdos478EndpointCertificate
import Erdos478ValuationLogBudget

/-! Logarithmic cost of both endpoint scales, including all prime multiplicities. -/
namespace Erdos478.EndpointSpacing
open Finset Real
open scoped Classical
noncomputable section

theorem endpoint_log {h r : ℕ} (hh : 0<h) (hr : 0<r) :
    log (endpointCert h r) ≤ 18*(h:ℝ)^2*(r:ℝ)^3*log ((h:ℝ)+1) := by
  have a : (1:ℝ)≤h := by exact_mod_cast hh
  have b : (1:ℝ)≤r := by exact_mod_cast hr
  have tip := log_le_log (Nat.cast_pos.mpr (endpointCert_pos h r)) (show (endpointCert h r:ℝ)≤
    ((2*((h:ℝ)+1)^(2*r))^(h*(h*(r+1)*(2*r+1)))) by exact_mod_cast endpointCert_bound h r)
  rw [log_pow,log_mul (by norm_num) (by positivity),log_pow] at tip
  push_cast at tip
  have L : 0≤log ((h:ℝ)+1) := log_nonneg (by linarith)
  have small := log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ)≤h+1 by linarith)
  have t : log 2+2*r*log ((h:ℝ)+1)≤3*r*log ((h:ℝ)+1) := by
    nlinarith only [small,mul_nonneg (sub_nonneg.mpr b) L]
  have f : (h:ℝ)*(h*(r+1)*(2*r+1))≤6*h^2*r^2 := calc
    _ ≤ (h:ℝ)*(h*(2*r)*(3*r)) := by gcongr <;> linarith
    _ = _ := by ring
  apply tip.trans
  calc
    _ ≤ (6*(h:ℝ)^2*r^2)*(3*r*log ((h:ℝ)+1)) := mul_le_mul f t
      (by positivity) (by positivity)
    _ = _ := by ring

def boxWeight (p h r : ℕ) : ℝ := ((endpointCert h r).factorization p:ℝ)/((h:ℝ)^2*r^3)

theorem boxWeight_nonneg (p h r : ℕ) : 0≤boxWeight p h r := by unfold boxWeight; positivity

theorem box_log_budget (P : Finset ℕ) {h r : ℕ} (hh : 0<h) (hr : 0<r) :
    ∑ p∈P,boxWeight p h r*log p ≤ 18*log ((h:ℝ)+1) := by
  have val := (PrimeSpacing.valuation_log_le P (endpointCert h r)).trans (endpoint_log hh hr)
  have e (p : ℕ) : boxWeight p h r*log p =
      ((endpointCert h r).factorization p*log (p:ℝ))/((h:ℝ)^2*r^3) := by unfold boxWeight;ring
  simp_rw [e]
  rw [←sum_div,div_le_iff₀ (by positivity)]
  linarith only [val]

#print axioms endpoint_log
#print axioms box_log_budget
end
end Erdos478.EndpointSpacing
