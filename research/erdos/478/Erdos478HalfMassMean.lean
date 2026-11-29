import Erdos478SeparatedHalfMass
import Erdos478ReturnCoefficientMeans
import Erdos478SeparableRootMean

/-! The mean certified half count from the first n even gaps is exactly n/2. -/
namespace Erdos478.HalfDeficitDensity
open Finset Filter Topology RootMoments RobustHalves SplittingDensity ReturnSpectrum
noncomputable section

theorem one_half_mean (A : PrimeAverage) {r : ℕ} (pos : 0 < r) :
    Tendsto (fun X => A.avg X (fun p => (((starts (2*r) p).card / 2 : ℕ) : ℝ)))
      atTop (𝓝 (1/2 : ℝ)) := by
  let k := 2*r
  have hk : 2 ≤ k := by dsimp [k]; omega
  apply CollisionLaw.mean_of_change A (b:=(1/2 : ℝ) • coeff k) (max (cutoff k) ((k+2)^(k^2)))
  · intro p big prime
    let : Fact p.Prime := ⟨prime⟩
    have even := start_count_even pos ((le_max_left ..).trans_lt big)
    obtain ⟨q,hq⟩ := even
    change (((starts k p).card / 2 : ℕ) : ℝ) = (1/2 : ℝ)*((layer p k).card:ℝ)
    rw [fixed_gap_layer prime (by omega) ((le_max_right ..).trans_lt big),← starts_count (by omega)]
    change (starts k p).card = q+q at hq
    rw [hq,show (q+q)/2=q by omega,Nat.cast_add]
    ring
  · simp only [map_smul,smul_eq_mul]
    simpa only [mul_one] using (coefficient_mean A hk).const_mul (1/2 : ℝ)

theorem half_mass_mean (A : PrimeAverage) (n : ℕ) :
    Tendsto (fun X => A.avg X (fun p => (halfMass n p:ℝ))) atTop (𝓝 ((n:ℝ)/2)) := by
  have repr : (fun p => (halfMass n p:ℝ)) =
      ∑ r : Fin n, (fun p => (((starts (2*(r.val+1)) p).card/2:ℕ):ℝ)) := by
    funext p
    simp only [halfMass,Nat.cast_sum,Finset.sum_apply]
  simp only [repr,map_sum]
  have h := tendsto_finsetSum (univ : Finset (Fin n)) (fun r _ => one_half_mean A (Nat.succ_pos r.val))
  simpa [div_eq_mul_inv] using h

#print axioms one_half_mean
#print axioms half_mass_mean
end
end Erdos478.HalfDeficitDensity
