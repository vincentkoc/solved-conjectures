import Erdos478FixedSizeFactorialMoments
import Erdos478TrimmedMomentFrontier

/-! Uniform sampling without replacement at any size at least half the
factorial interval preserves nearly one quarter of the matching with
an exponential lower-tail bound. -/
namespace Erdos478.IndexRestrictions
open Finset

theorem gaussian_half_restrictions {p H : ℕ} {s : Finset ℕ} (hp : p.Prime)
    (bound : ∀ k∈s,k≤H) (cut : (2*H+2)^(H^2)<p) {m r : ℕ} (hm : m≤p-1)
    (half : p-1≤2*m+1) {δ : ℝ} (pos : 0≤δ) (small : (r:ℝ)≤(1-δ)*(edges s p).card/4) :
    layerFailure p m r≤2*Real.exp (-δ^2*(edges s p).card/8) := by
  let d := (edges s p).card
  let z := Real.exp (-δ)
  have pz : 0<z := Real.exp_pos _
  have lz : z≤1 := Real.exp_le_one_iff.mpr (by linarith)
  have h := uniform_marked_tail hp bound cut r pz.le lz
  have quadratic : z≤1-δ+δ^2/2 := TrimmedGaps.quadratic_exp_neg pos
  let a := (-δ+δ^2/2)/4
  have one : (3+z)/4 ≤ Real.exp a := by
    apply le_trans _ (Real.add_one_le_exp a)
    dsimp [a];linarith
  have pow : ((3+z)/4)^d≤Real.exp (d*a) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) one _
  have combined := h.trans pow
  have bad : ((badSubsets p r).card:ℝ)/2^(p-1)≤Real.exp (d*a+δ*r) := by
    apply (le_div_iff₀ (pow_pos pz r)).mpr combined |>.trans_eq
    rw [←Real.exp_nat_mul,←Real.exp_sub]
    congr 1
    ring
  have expbd : (d:ℝ)*a+δ*r≤-δ^2*d/8 := by
    have mult := mul_le_mul_of_nonneg_left small pos
    dsimp only [a,d] at *
    linarith only [mult]
  exact (layer_vs_uniform p r hm half).trans (mul_le_mul_of_nonneg_left (bad.trans (Real.exp_le_exp.mpr expbd)) (by norm_num))

#print axioms gaussian_half_restrictions
end Erdos478.IndexRestrictions
