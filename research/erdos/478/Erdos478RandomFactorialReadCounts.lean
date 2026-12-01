import Erdos478SparseObservationFrames
import Mathlib.Analysis.SpecificLimits.Basic

/-! The random mask is drawn independently of all factorial values.
Its score and its read count have a uniform exceptional probability. -/
namespace Erdos478.ThinnedImages
open Finset Filter
open scoped Classical Topology

def precision (p : ℕ) := level (frame p)
def window (p : ℕ) := Ico 1 p
noncomputable def target (p : ℕ) : ℝ := (((window p).image (fun i : ℕ ↦ i.factorial%p)).card:ℝ)/p
noncomputable def readout (p : ℕ) (J : Finset ℕ) : ℝ := sparseScore (precision p) (fun i : ℕ ↦ i.factorial%p) J/p
noncomputable def maskChance (p : ℕ) (P : Finset ℕ → Prop) : ℝ := chance (window p) (sampleRate (precision p)) P

theorem precision_grows : Tendsto precision atTop atTop := level_grows.comp frame_grows

theorem tolerance_vanishes : Tendsto (fun p ↦ tolerance (precision p)) atTop (𝓝 0) := by
  have unit : Tendsto (fun p ↦ (1/2:ℝ)^(precision p)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp precision_grows
  simpa only [tolerance,mul_zero] using unit.const_mul 2

theorem rate_vanishes : Tendsto (fun p ↦ sampleRate (precision p)) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp precision_grows)

theorem canonical_failure : ∀ᶠ p : ℕ in atTop,
    maskChance p (fun J ↦ tolerance (precision p)≤|readout p J-target p| ∨
      2*sampleRate (precision p)≤(J.card:ℝ)/p)≤risk (frame p) := by
  filter_upwards [eventually_ge_atTop 5,frame_grows.eventually level_fits] with p hp fit
  let T := frame p
  let m := precision p
  have mem := full_interval_fits hp
  have pu : p≤T^4 := by exact Nat.le_of_lt_succ (mem_range.mp (mem_product.mp (mem_filter.mp mem).1).1)
  have sub : window p⊆Ico 1 (T^4+1) := Ico_subset_Ico (by rfl) (by omega)
  let P (J : Finset ℕ) := tolerance m≤|readout p J-target p| ∨ 2*sampleRate m≤(J.card:ℝ)/p
  have s0 : 0≤sampleRate m := inv_nonneg.mpr (by positivity)
  have s1 : sampleRate m≤1 := (inv_le_one₀ (by exact_mod_cast fit.1)).mpr (by exact_mod_cast fit.1)
  change chance (window p) _ P≤_
  rw [←chance_project sub]
  apply (chance_mono _ s0 s1 ?_).trans (common_mask_mass fit.1 fit.2)
  intro J _ bad good
  have keep := good _ mem
  have eq : 1+(p-1)=p := by omega
  have rz : residue (p,1,p-1)=(fun i : ℕ ↦ i.factorial%p) := rfl
  simp only [indices,rz,eq,Nat.card_Ico] at keep
  have pp : 0<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
  have len : ((p-1:ℕ):ℝ)≤p := by exact_mod_cast Nat.sub_le p 1
  rcases bad with error|size
  · change tolerance m≤|sparseScore m _ (J∩window p)/p-(((window p).image _).card:ℝ)/p| at error
    rw [←sub_div,abs_div,abs_of_pos pp,le_div_iff₀ pp] at error
    have hab := keep.1.trans_le (mul_le_mul_of_nonneg_right len (by unfold tolerance;positivity))
    exact (not_le_of_gt hab) (by simpa only [window,mul_comm (tolerance m)] using error)
  · have small := keep.2.trans_le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left len (by norm_num : (0:ℝ)≤2)) s0)
    apply (not_le_of_gt small)
    have big := (le_div_iff₀ pp).mp size
    simpa only [window,mul_assoc,mul_comm (sampleRate m)] using big

theorem accurate {ε η : ℝ} (ep : 0<ε) (et : 0<η) : ∀ᶠ p : ℕ in atTop,
    maskChance p (fun J ↦ ε≤|readout p J-target p|)<η := by
  filter_upwards [canonical_failure,tolerance_vanishes.eventually_lt_const ep,
    (risk_vanishes.comp frame_grows).eventually_lt_const et,precision_grows.eventually_ge_atTop 1] with p fail tol rat pos
  have s0 : 0≤sampleRate (precision p) := inv_nonneg.mpr (by positivity)
  have s1 : sampleRate (precision p)≤1 := (inv_le_one₀ (by exact_mod_cast pos)).mpr (by exact_mod_cast pos)
  exact (chance_mono _ s0 s1 (fun J _ h ↦ Or.inl (tol.le.trans h))).trans_lt (fail.trans_lt rat)

theorem sparse_reads {ε η : ℝ} (ep : 0<ε) (et : 0<η) : ∀ᶠ p : ℕ in atTop,
    maskChance p (fun J ↦ ε≤(J.card:ℝ)/p)<η := by
  filter_upwards [canonical_failure,rate_vanishes.eventually_lt_const (half_pos ep),
    (risk_vanishes.comp frame_grows).eventually_lt_const et,precision_grows.eventually_ge_atTop 1] with p fail tol rat pos
  have s0 : 0≤sampleRate (precision p) := inv_nonneg.mpr (by positivity)
  have s1 : sampleRate (precision p)≤1 := (inv_le_one₀ (by exact_mod_cast pos)).mpr (by exact_mod_cast pos)
  exact (chance_mono _ s0 s1 (fun J _ h ↦ Or.inr ((show 2*sampleRate (precision p)≤ε by linarith).trans h))).trans_lt (fail.trans_lt rat)

end Erdos478.ThinnedImages

#print axioms Erdos478.ThinnedImages.precision
#print axioms Erdos478.ThinnedImages.window
#print axioms Erdos478.ThinnedImages.target
#print axioms Erdos478.ThinnedImages.readout
#print axioms Erdos478.ThinnedImages.maskChance
#print axioms Erdos478.ThinnedImages.precision_grows
#print axioms Erdos478.ThinnedImages.tolerance_vanishes
#print axioms Erdos478.ThinnedImages.rate_vanishes
#print axioms Erdos478.ThinnedImages.canonical_failure
#print axioms Erdos478.ThinnedImages.accurate
#print axioms Erdos478.ThinnedImages.sparse_reads
