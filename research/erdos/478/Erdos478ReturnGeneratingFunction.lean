import Erdos478SummableReturnSpectrum
import Mathlib.Analysis.SpecificLimits.Normed

/-! The prime mean of the factorial nearest-return polynomial in the open unit interval. -/
namespace Erdos478.ReturnSpectrum
open Finset Filter Topology GapDensity
noncomputable section

def generating (p : ℕ) (z : ℝ) := weightedDeficit (fun k => z^k) p

theorem at_one (p : ℕ) : generating p 1=(p-1-((Ico 1 p).image (fun i => i.factorial%p)).card:ℕ) := by
  simpa [generating] using unit_weight p

theorem geometric_tail {z : ℝ} (hz : |z|<1) :
    (∑' k : ℕ, if 2≤k then z^k else 0)=z^2/(1-z) := by
  let f (k : ℕ) : ℝ := if 2≤k then z^k else 0
  have sg := summable_geometric_of_norm_lt_one (x:=z) (by simpa only [Real.norm_eq_abs] using hz)
  have summ : Summable f := by
    apply sg.congr_cofinite
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop 2] with k hk
    simp [f,hk]
  have e := summ.sum_add_tsum_nat_add 2
  have hsum : ∑ k∈range 2,f k=0 := by norm_num [f,sum_range_succ]
  rw [hsum,zero_add] at e
  change (∑' k,f k)=_
  rw [←e]
  simp only [f,show ∀ n : ℕ, 2≤n+2 from fun _ => by omega,if_true,pow_add,tsum_mul_right]
  rw [tsum_geometric_of_norm_lt_one (by simpa only [Real.norm_eq_abs] using hz)]
  ring

theorem geometric_mean (pit : DegreeOnePrimeIdealTheorem) {z : ℝ} (hz : |z|<1) :
    Tendsto (fun X => ordinary X (fun p => generating p z)) atTop (𝓝 (z^2/(1-z))) := by
  have summ := summable_pow_mul_geometric_of_norm_lt_one 1 (r:=|z|)
    (by simpa only [Real.norm_eq_abs,abs_abs] using hz)
  have h := full_weighted_mean pit (fun k => z^k) (by simpa only [abs_pow,pow_one,mul_comm] using summ)
  rw [geometric_tail hz] at h
  exact h

#print axioms generating
#print axioms at_one
#print axioms geometric_tail
#print axioms geometric_mean
end
end Erdos478.ReturnSpectrum
