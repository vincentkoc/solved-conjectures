import ThetaHardySignedTailSplit

/-! At linear heights the signed subtotal is O(p), uniformly in all larger thresholds. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyPowerHeightTop
open ThetaHardySignedTailApproximation ThetaHardyThresholdSandwich ThetaHardyExtremeCutoff
open ThetaHardyPrimeExceptionFilter ThetaExtremeHardyLabels

lemma row (p h : ℕ) : |(S' h p:ℝ)|≤p := by
  rw [S']
  push_cast
  apply (abs_sum_le_sum_abs ..).trans
  simpa [abs_pow] using (show ((p-1:ℕ):ℝ)≤p by exact_mod_cast Nat.sub_le p 1)

theorem linear {a : ℝ} (ha : 0<a) : ∃ C : ℝ,0≤C ∧ ∀ᶠ p : ℕ in atTop,p.Prime → p%2=1 →
    ∀ y : ℝ,a*p≤y → |signedRows p (above p y)|≤C*p := by
  classical
  obtain ⟨H,h⟩ := exists_nat_gt (1/a)
  have Hpos : 0<H := by exact_mod_cast (div_pos one_pos ha).trans h
  refine ⟨(labels H).card,Nat.cast_nonneg _,?_⟩
  filter_upwards [eventually_eligible Hpos] with p el pr odd y large
  let : Fact p.Prime := ⟨pr⟩
  have den : 0<2*(H:ℝ)+1 := by positivity
  have threshold : cutoff p H≤a*p := by
    rw [cutoff,div_le_iff₀ den]
    have q := (div_lt_iff₀ ha).mp h
    nlinarith only [mul_le_mul_of_nonneg_right (show 2≤a*(2*(H:ℝ)+1) by nlinarith) (Nat.cast_nonneg (α:=ℝ) p)]
  have sub := outer odd ((gaps el).2.le.trans (threshold.trans large))
  have size := (card_le_card sub).trans card_image_le
  unfold signedRows
  apply (abs_sum_le_sum_abs ..).trans
  apply (sum_le_sum (s:=above p y) (fun h _ => row p h)).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) (Nat.cast_nonneg _)

theorem original {a : ℝ} (ha : 0<a) {y : ℕ → ℝ} (lo : ∀ᶠ p : ℕ in primes,a*p≤y p) :
    Tendsto (fun p : ℕ => signedRows p (above p (y p))/((p:ℝ)*log p)) primes (𝓝 0) := by
  obtain ⟨C,_,bound⟩ := linear ha
  have z := (tendsto_const_nhds (x:=C)).div_atTop (tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp top))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ z
  filter_upwards [lo,odd,top.eventually bound] with p low pr b
  have pp : (0:ℝ)<p := Nat.cast_pos.mpr pr.1.pos
  have lp : 0<log (p:ℝ) := log_pos (by exact_mod_cast pr.1.one_lt)
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (mul_pos pp lp)]
  apply (div_le_div_of_nonneg_right (b pr.1 pr.2 _ low) (mul_pos pp lp).le).trans_eq
  change C*p/((p:ℝ)*log (p:ℝ))=C/log (p:ℝ)
  field_simp

end Arxiv.«2501.03234».ThetaHardyPowerHeightTop
#print axioms Arxiv.«2501.03234».ThetaHardyPowerHeightTop.linear
#print axioms Arxiv.«2501.03234».ThetaHardyPowerHeightTop.original
