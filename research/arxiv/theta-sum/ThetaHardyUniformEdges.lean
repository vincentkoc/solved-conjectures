import ThetaHardyUniformMiddleLaw
import ThetaHardyUniformEdgeScale
import ThetaHardySignedTailUniform
import ThetaHardyPowerHeightTop

/-! Signed profile at either end of the height range on a refinement of the prime filter. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyUniformEdges
open ThetaHardyUniformMiddleLaw (residual)
open ThetaHardyPrimeExceptionFilter ThetaHardySignedTailApproximation ThetaHardyThresholdSandwich

lemma combine {l : Filter ℕ} {y : ℕ → ℝ} {c : ℝ}
    (high : Tendsto (fun p : ℕ => signedRows p (above p (y p))/((p:ℝ)*log p)) l (𝓝 (c/2)))
    (lg : Tendsto (fun p : ℕ => log ((p:ℝ)/y p)/log (p:ℝ)) l (𝓝 c)) :
    Tendsto (fun p : ℕ => residual p (y p)) l (𝓝 0) := by
  have e := high.sub (lg.div_const 2)
  rw [sub_self] at e
  exact e.congr fun p => by unfold ThetaHardyUniformMiddleLaw.residual;ring

theorem critical {l : Filter ℕ} (lpr : l≤primes) {y : ℕ → ℝ} {a b : ℝ} (ha : 0<a)
    (lo : ∀ᶠ p : ℕ in l,a≤y p/√(p:ℝ)) (hi : ∀ᶠ p : ℕ in l,y p/√(p:ℝ)≤b) :
    Tendsto (fun p : ℕ => residual p (y p)) l (𝓝 0) := by
  apply combine _ (ThetaHardyUniformEdgeScale.critical (top.mono_left lpr) ha lo hi)
  norm_num only [show ((1/2:ℝ)/2)=1/4 by norm_num]
  apply Metric.tendsto_nhds.mpr
  intro ε e
  have good : ∀ᶠ p : ℕ in primes,¬ThetaHardySignedTailUniform.exceptional a b ε p :=
    show thin (fun p => ¬¬ThetaHardySignedTailUniform.exceptional a b ε p) from
      mono (ThetaHardySignedTailUniform.original ha e) (fun _ _ h => Classical.not_not.mp h)
  filter_upwards [good.filter_mono lpr,odd.filter_mono lpr,lo,hi] with p ok pr left right
  have rt := sqrt_pos.mpr (Nat.cast_pos.mpr pr.1.pos : (0:ℝ)<p)
  rw [Real.dist_eq]
  apply lt_of_not_ge
  intro wrong
  apply ok ⟨y p/√(p:ℝ),⟨left,right⟩,Or.inl ?_⟩
  simpa only [ThetaHardySignedTailSplit.high,div_mul_cancel₀ _ rt.ne'] using wrong

theorem linear {l : Filter ℕ} (lpr : l≤primes) {y : ℕ → ℝ} {a b : ℝ} (ha : 0<a) (hb : 0<b)
    (yp : ∀ᶠ p in l,0<y p) (lo : ∀ᶠ p : ℕ in l,a≤(p:ℝ)/y p) (hi : ∀ᶠ p : ℕ in l,(p:ℝ)/y p≤b) :
    Tendsto (fun p : ℕ => residual p (y p)) l (𝓝 0) := by
  have P := top.mono_left lpr
  apply combine _ (ThetaHardyUniformEdgeScale.bounded P ha lo hi)
  rw [zero_div]
  obtain ⟨C,_,bound⟩ := ThetaHardyPowerHeightTop.linear (one_div_pos.mpr hb)
  have D := (tendsto_const_nhds (x:=C)).div_atTop (tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp P))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ D
  filter_upwards [odd.filter_mono lpr,P.eventually bound,hi,yp] with p pr bnd h pos
  have pp : (0:ℝ)<p := Nat.cast_pos.mpr pr.1.pos
  have lp := log_pos (show (1:ℝ)<p by exact_mod_cast pr.1.one_lt)
  have low : 1/b*(p:ℝ)≤y p := by
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ hb]
    simpa [mul_comm] using (div_le_iff₀ pos).mp h
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (mul_pos pp lp)]
  apply (div_le_div_of_nonneg_right (bnd pr.1 pr.2 _ low) (mul_pos pp lp).le).trans_eq
  change C*p/((p:ℝ)*log (p:ℝ))=C/log (p:ℝ)
  field_simp

end Arxiv.«2501.03234».ThetaHardyUniformEdges
#print axioms Arxiv.«2501.03234».ThetaHardyUniformEdges.critical
#print axioms Arxiv.«2501.03234».ThetaHardyUniformEdges.linear
