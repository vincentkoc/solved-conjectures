import Erdos478CalibratedFactorialSupportSamples

/-! Fixed prescribed accuracy requires a constant multiple of p/log p
reads with high probability, at every sufficiently large modulus. -/
namespace Erdos478.BinomialReadout
open Finset Filter ThinnedImages
open scoped Classical Topology

theorem degree_grows : Tendsto degree atTop atTop := by
  apply tendsto_atTop.mpr
  intro n
  filter_upwards [frame_grows.eventually_ge_atTop (1024^n)] with p big
  exact Nat.le_log_of_pow_le (by decide) big

noncomputable def fixedRate (m p : ℕ) := rate (degree p) m

theorem fixed_precision {p m : ℕ} (positive : 0<degree p) : accuracy (fixedRate m) p=m := by
  have nz : (degree p:ℝ)≠0 := by exact_mod_cast positive.ne'
  simp [accuracy,fixedRate,rate,div_mul_cancel₀ _ nz]

theorem fixed_log_reads {p m : ℕ} (hp : 2≤p) (positive : 0<degree p) :
    2*fixedRate m p*Real.log p≤8*m*Real.log 1024 := by
  have dk : 0<(degree p:ℝ) := by exact_mod_cast positive
  have one : (1:ℝ)≤degree p := by exact_mod_cast positive
  have logp := log_budget (show 0<p by omega)
  have sign : 0≤Real.log 1024 := Real.log_nonneg (by norm_num)
  have limit : Real.log p≤4*Real.log 1024*(degree p:ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left one sign]
  unfold fixedRate rate
  rw [←mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ dk]
  nlinarith [mul_le_mul_of_nonneg_left limit (show 0≤2*(m:ℝ) by positivity)]

theorem fixed_accuracy (m : ℕ) (mp : 0<m) : ∀ᶠ p : ℕ in atTop,
    probability (fixedRate m) p (fun J ↦ tolerance m≤|normalized (fixedRate m) p J-target p| ∨
      8*m*Real.log 1024*p/Real.log p≤(J.card:ℝ))≤risk (frame p) := by
  filter_upwards [degree_grows.eventually_ge_atTop (2*m),eventually_ge_atTop 5] with p fit hp
  have dp : 0<degree p := by omega
  have ⟨pos,half⟩ := rate_range mp fit
  have pm := fixed_precision (m:=m) dp
  have bound := canonical_risk hp pos.le half (s:=fixedRate m) (by rw [pm];exact mp)
  rw [pm] at bound
  apply (chance_mono _ pos.le (by linarith : rate (degree p) m≤1) ?_).trans bound
  intro J _ bad
  apply bad.imp id
  intro many
  have den : 0<Real.log p := Real.log_pos (by exact_mod_cast (show 1<p by omega))
  have pp : 0<(p:ℝ) := by exact_mod_cast (show 0<p by omega)
  apply (le_div_iff₀ pp).mpr
  have key := (le_div_iff₀ den).mpr (fixed_log_reads (m:=m) (by omega : 2≤p) dp)
  calc
    _ ≤ (8*m*Real.log 1024/Real.log p)*p := mul_le_mul_of_nonneg_right key pp.le
    _ = _ := div_mul_eq_mul_div ..
    _ ≤ _ := many

end Erdos478.BinomialReadout

#print axioms Erdos478.BinomialReadout.degree_grows
#print axioms Erdos478.BinomialReadout.fixedRate
#print axioms Erdos478.BinomialReadout.fixed_precision
#print axioms Erdos478.BinomialReadout.fixed_log_reads
#print axioms Erdos478.BinomialReadout.fixed_accuracy
