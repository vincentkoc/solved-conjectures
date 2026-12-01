import Erdos478DyadicProfileRecovery
import Mathlib.Analysis.SpecificLimits.Normed

/-! The observation cutoff is little-o of the cube root of the prime.
The explicit dyadic formula gives the sharper order p^(3/10) log p. -/
namespace Erdos478.ProfileRecovery
open Filter
open scoped Topology

def scaleIndex (p : ℕ) := Nat.log 2 p/10
def observationEnd (p : ℕ) := sampleCutoff (scaleIndex p+1)

theorem scale_bracket {p : ℕ} (pos : 0<p) : 2^(10*scaleIndex p)≤p ∧ p<2^(10*(scaleIndex p+1)) := by
  have lo : 10*scaleIndex p≤Nat.log 2 p := by unfold scaleIndex;omega
  have hi : Nat.log 2 p<10*(scaleIndex p+1) := by unfold scaleIndex;omega
  exact ⟨Nat.pow_le_of_le_log pos.ne' lo,(Nat.log_lt_iff_lt_pow (by decide) pos.ne').mp hi⟩

theorem scale_unbounded : Tendsto scaleIndex atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro k
  refine ⟨2^(10*k),fun p hp ↦ ?_⟩
  have h := Nat.le_log_of_pow_le (by decide : 1<2) hp
  unfold scaleIndex
  omega

theorem cutoff_cube_bound {p : ℕ} (pos : 0<p) (jpos : 1≤scaleIndex p) :
    ((observationEnd p:ℝ)^3/p)≤600^3*((scaleIndex p:ℝ)^3/(2:ℝ)^scaleIndex p) := by
  let j := scaleIndex p
  have sp : 1≤(2:ℕ)^(3*j) := Nat.one_le_two_pow
  have bound : sampleCutoff (j+1)≤600*j*2^(3*j) := by
    rw [cutoff_size,show 3*(j+1)=3*j+3 by omega,pow_add]
    have le : 8*(24+20*(j+1))+1≤600*j := by change 1≤j at jpos;omega
    have times := Nat.mul_le_mul_right (2^(3*j)) le
    norm_num at times ⊢
    nlinarith
  have br : (2:ℝ)^(10*j)≤p := by exact_mod_cast (scale_bracket pos).1
  have cc : (observationEnd p:ℝ)≤600*j*(2:ℝ)^(3*j) := by exact_mod_cast bound
  calc
    _ ≤ (600*(j:ℝ)*2^(3*j))^3/2^(10*j) := by gcongr
    _ = 600^3*((j:ℝ)^3/2^j) := by
      have eq : (2:ℝ)^(10*j)=(2^(3*j))^3*2^j := by rw [←pow_mul,←pow_add];congr 1;omega
      rw [eq]
      field_simp

theorem subcube_observations : Tendsto (fun p : ℕ ↦ (observationEnd p:ℝ)^3/p) atTop (𝓝 0) := by
  have base := (tendsto_pow_const_div_const_pow_of_one_lt 3 (by norm_num : (1:ℝ)<2)).comp scale_unbounded
  apply squeeze_zero' (Eventually.of_forall fun p ↦ by positivity)
  · filter_upwards [eventually_ge_atTop 1,scale_unbounded.eventually_ge_atTop 1] with p hp hj
    exact cutoff_cube_bound hp hj
  · simpa only [Function.comp_apply,mul_zero] using base.const_mul (600^3:ℝ)

end Erdos478.ProfileRecovery

#print axioms Erdos478.ProfileRecovery.scaleIndex
#print axioms Erdos478.ProfileRecovery.observationEnd
#print axioms Erdos478.ProfileRecovery.scale_bracket
#print axioms Erdos478.ProfileRecovery.scale_unbounded
#print axioms Erdos478.ProfileRecovery.cutoff_cube_bound
#print axioms Erdos478.ProfileRecovery.subcube_observations
