import Erdos722DensePairMeanLimits
import Erdos722InvolutionMeanApproximation

/-! Limiting coefficients for the invariant-block and exchanged-pair means
when the shift is one prescribed involution and each block has size twice the rank. -/
namespace Erdos722.PrescribedInvolution
open Finset Filter Topology HigherRegularPacking DenseRegularCollisions RegularPoisson RegularPacking SparseTarget
noncomputable section

theorem boundary_factorial (r : ℕ) :
    ((2*r).factorial:ℝ)=((2*r).choose r:ℝ)*r.factorial*r.factorial := by
  exact_mod_cast (by simpa only [show 2*r-r=r by omega] using
    (Nat.choose_mul_factorial_mul_factorial (by omega : r≤2*r)).symm :
    (2*r).factorial=(2*r).choose r*r.factorial*r.factorial)

theorem singleton_scale_limit (r : ℕ) :
    Tendsto (fun v => selfEnvelope v r (2*r)) atTop (𝓝 (1/(2:ℝ)^r)) := by
  have lim := even_self_power_limit (by omega : r≤2*r) (show 2∣2*r from dvd_mul_right ..)
  rw [show (2*r)/2=r by omega,show ((1+r+r:ℕ):ℤ)-(2*r:ℕ)=1 by push_cast; ring] at lim
  have hl : Tendsto (fun v => selfEnvelope v r (2*r)) atTop
      (𝓝 (((2*r).factorial:ℝ)/(((2*r).choose r:ℝ)*r.factorial*r.factorial*2^r))) := by
    apply lim.congr'
    filter_upwards [eventually_gt_atTop 0] with v hv
    simp only [zpow_one,mul_div_cancel_left₀ _ (by exact_mod_cast hv.ne' : (v:ℝ)≠0)]
  have pos : 0<((2*r).choose r:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : r≤2*r)
  convert hl using 2
  rw [boundary_factorial]
  field_simp

theorem pair_scale_limit (r : ℕ) :
    Tendsto (fun v => principalScale v r (2*r)) atTop (𝓝 (1/(2*((2*r).choose r:ℝ)))) := by
  have lim := principal_scale_limit (by omega : r≤2*r) (le_refl (2*r))
  convert lim using 2
  simp only [fullRate,show 2*r-r=r by omega,boundary_factorial,pow_two]
  field_simp

theorem singleton_mean_factor {G : Type*} [Group G] [Fintype G] (D : Finset (Finset G))
    {s : G} (order : orderOf s=2) (r : ℕ) (fits : 2*r≤Fintype.card G) :
    blockMean (2*r) D (fixedBlocks s (2*r))=coverage D r (2*r)*selfEnvelope (Fintype.card G) r (2*r) := by
  have a : ((2*r).choose r:ℝ)≠0 := by exact_mod_cast (Nat.choose_pos (by omega : r≤2*r)).ne'
  have b : ((Fintype.card G).choose r:ℝ)≠0 := by exact_mod_cast (Nat.choose_pos (by omega : r≤Fintype.card G)).ne'
  simp only [blockMean,involution_fixed_count order,coverage,selfEnvelope,selfNumerator,
    if_pos (show 2∣2*r from dvd_mul_right ..),show (2*r)/2=r by omega]
  field_simp

#print axioms boundary_factorial
#print axioms singleton_scale_limit
#print axioms pair_scale_limit
#print axioms singleton_mean_factor
end
end Erdos722.PrescribedInvolution
