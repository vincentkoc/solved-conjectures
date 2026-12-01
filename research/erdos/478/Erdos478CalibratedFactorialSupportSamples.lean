import Erdos478VanishingLogSampleRates
import Erdos478RandomFactorialReadCounts

/-! For each modulus choose the retention probability in advance.
The same chosen rate controls support and read count on the canonical interval. -/
namespace Erdos478.BinomialReadout
open Finset Filter ThinnedImages
open scoped Classical Topology

noncomputable def normalized (s : ℕ → ℝ) (p : ℕ) (J : Finset ℕ) :=
  estimate (s p) (degree p) (fun i : ℕ ↦ i.factorial%p) J/p

noncomputable def probability (s : ℕ → ℝ) (p : ℕ) := chance (window p) (s p)

theorem canonical_risk {s : ℕ → ℝ} {p : ℕ} (hp : 5≤p) (lo : 0≤s p) (hi : s p≤1/2) (pm : 0<accuracy s p) :
    probability s p (fun J ↦ tolerance (accuracy s p)≤|normalized s p J-target p| ∨
      2*s p≤(J.card:ℝ)/p)≤risk (frame p) := by
  let T := frame p
  let m := accuracy s p
  have fit := accuracy_fits lo hi pm
  have mem := full_interval_fits hp
  have pu : p≤T^4 := Nat.le_of_lt_succ (mem_range.mp (mem_product.mp (mem_filter.mp mem).1).1)
  have sub : window p⊆Ico 1 (T^4+1) := Ico_subset_Ico (by rfl) (by omega)
  let P (J : Finset ℕ) := tolerance m≤|normalized s p J-target p| ∨ 2*s p≤(J.card:ℝ)/p
  have su : s p≤1 := by linarith
  change chance (window p) (s p) P≤_
  rw [←chance_project sub]
  apply (chance_mono _ lo su ?_).trans (common_risk pm fit.1 fit.2 hi (degree_fits (by omega)))
  intro J _ bad good
  have keep := good _ mem
  have eq : 1+(p-1)=p := by omega
  have rz : residue (p,1,p-1)=(fun i : ℕ ↦ i.factorial%p) := rfl
  simp only [indices,rz,eq,Nat.card_Ico] at keep
  have pp : 0<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
  have len : ((p-1:ℕ):ℝ)≤p := by exact_mod_cast Nat.sub_le p 1
  rcases bad with error|size
  · change tolerance m≤|estimate (s p) (degree p) _ (J∩window p)/p-(((window p).image _).card:ℝ)/p| at error
    rw [←sub_div,abs_div,abs_of_pos pp,le_div_iff₀ pp] at error
    have hab := keep.1.trans_le (mul_le_mul_of_nonneg_right len (by unfold tolerance;positivity))
    exact (not_le_of_gt hab) (by simpa only [window,mul_comm (tolerance m)] using error)
  · have small := keep.2.trans_le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left len (by norm_num : (0:ℝ)≤2)) lo)
    apply (not_le_of_gt small)
    have big := (le_div_iff₀ pp).mp size
    simpa only [window,mul_assoc,mul_comm (s p)] using big

theorem calibrated {L : Filter ℕ} (base : L≤atTop) {s : ℕ → ℝ}
    (bounds : ∀ᶠ p in L,0≤s p ∧ s p≤1/2) (signal : Tendsto (fun p ↦ s p*Real.log p) L atTop)
    {ε η : ℝ} (ep : 0<ε) (et : 0<η) : ∀ᶠ p in L,
      probability s p (fun J ↦ ε≤|normalized s p J-target p| ∨ 2*s p≤(J.card:ℝ)/p)<η := by
  have m := accuracy_grows base bounds signal
  have v : Tendsto (fun p ↦ tolerance (accuracy s p)) L (𝓝 0) := by
    have t := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).comp m
    simpa only [tolerance,mul_zero,Function.comp_apply] using t.const_mul 2
  filter_upwards [(eventually_ge_atTop 5).filter_mono base,bounds,m.eventually_ge_atTop 1,v.eventually_lt_const ep,
    ((risk_vanishes.comp frame_grows).eventually_lt_const et).filter_mono base] with p hp hr pm err risk'
  exact (chance_mono _ hr.1 (by linarith [hr.2]) (fun J _ bad ↦ bad.imp (fun le ↦ err.le.trans le) id)).trans_lt
    ((canonical_risk hp hr.1 hr.2 pm).trans_lt risk')

end Erdos478.BinomialReadout

#print axioms Erdos478.BinomialReadout.normalized
#print axioms Erdos478.BinomialReadout.probability
#print axioms Erdos478.BinomialReadout.canonical_risk
#print axioms Erdos478.BinomialReadout.calibrated
