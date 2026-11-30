import ThetaHardyPrimeDensityFilter
import ThetaPrimeLaw

/-! Prime mean-square reconstruction implies reconstruction in density relative to the prime count. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyBudgetMeanSquare
open ThetaNaturalPrimeMeans (primeMean)
open ThetaPrimeDensity (primeSet)
open ThetaHardyPrimeDensityFilter (ordinary zeroDensity)

theorem density {f : ℕ → ℝ} (mean : Tendsto (primeMean (fun p => (f p)^2)) atTop (𝓝 0)) :
    Tendsto f ordinary (𝓝 0) := by
  classical
  apply Metric.tendsto_nhds.mpr
  intro ε he
  change zeroDensity (fun p => ¬dist (f p) 0<ε)
  have lim := mean.const_mul (1/ε^2)
  rw [mul_zero] at lim
  apply squeeze_zero (fun _ => by positivity) _ lim
  intro X
  let bad (p : ℕ) : ℝ := if ε≤|f p| then 1 else 0
  have point (p : ℕ) : bad p≤(1/ε^2)*(f p)^2 := by
    unfold bad
    split_ifs with h
    · have bnd := mul_self_le_mul_self he.le h
      rw [←sq,←sq,sq_abs] at bnd
      rw [one_div,←div_eq_inv_mul,le_div_iff₀ (sq_pos_of_pos he),one_mul]
      exact bnd
    · positivity
  have m := ThetaPrimeLaw.mean_mono point X
  have badMean : primeMean bad X=((primeSet (fun p => ¬dist (f p) 0<ε) X).card:ℝ)/X.primeCounting := by
    have same : ((Nat.primesLE X).filter fun p => ε≤|f p|)=primeSet (fun p => ¬dist (f p) 0<ε) X := by
      ext p;simp [primeSet]
    simp only [primeMean,bad,←sum_filter,sum_const,nsmul_eq_mul,mul_one,same]
  rw [badMean,primeMean,←mul_sum,mul_div_assoc] at m
  exact m

end Arxiv.«2501.03234».ThetaHardyBudgetMeanSquare
#print axioms Arxiv.«2501.03234».ThetaHardyBudgetMeanSquare.density
