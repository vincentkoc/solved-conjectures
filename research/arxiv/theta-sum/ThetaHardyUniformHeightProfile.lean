import ThetaHardyUniformEdges

/-! Simultaneous signed theta profile at every real height from a square-root multiple to a linear multiple. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyUniformHeightProfile
open ThetaHardyUniformMiddleLaw (residual)
open ThetaHardyPrimeExceptionFilter

theorem curve {a b : ℝ} (ha : 0<a) (hb : 0<b) {y : ℕ → ℝ}
    (low : ∀ᶠ p : ℕ in primes,a*√(p:ℝ)≤y p) (high : ∀ᶠ p : ℕ in primes,y p≤b*p) :
    Tendsto (fun p : ℕ => residual p (y p)) primes (𝓝 0) := by
  apply (tendsto_iff_ultrafilter ..).mpr
  intro F lpr
  have pp := odd.filter_mono lpr
  have l := low.filter_mono lpr
  have h := high.filter_mono lpr
  have yp : ∀ᶠ p : ℕ in F,0<y p := by
    filter_upwards [pp,l] with p pr le
    exact (mul_pos ha (sqrt_pos.mpr (Nat.cast_pos.mpr pr.1.pos))).trans_le le
  have lo : ∀ᶠ p : ℕ in F,a≤y p/√(p:ℝ) := by
    filter_upwards [pp,l] with p pr le
    exact (le_div_iff₀ (sqrt_pos.mpr (Nat.cast_pos.mpr pr.1.pos))).mpr le
  rcases ThetaHardyUniformEdgeScale.dichotomy F (fun p : ℕ => y p/√(p:ℝ)) with Y|⟨C,c⟩
  · rcases ThetaHardyUniformEdgeScale.dichotomy F (fun p : ℕ => (p:ℝ)/y p) with V|⟨D,d⟩
    · exact ThetaHardyUniformMiddleLaw.original lpr V Y
    · have base : ∀ᶠ p : ℕ in F,1/b≤(p:ℝ)/y p := by
        filter_upwards [h,yp] with p hi y₀
        rw [div_le_div_iff₀ hb y₀,one_mul];simpa only [mul_comm] using hi
      have bound : ∀ᶠ p : ℕ in F,(p:ℝ)/y p≤ max 1 D := d.mono (fun _ u => u.trans (le_max_right ..))
      exact ThetaHardyUniformEdges.linear lpr (one_div_pos.mpr hb) (lt_of_lt_of_le zero_lt_one (le_max_left ..)) yp base bound
  · exact ThetaHardyUniformEdges.critical lpr ha lo c

def exceptional (a b ε : ℝ) (p : ℕ) := ∃ y : ℝ,a*√(p:ℝ)≤y ∧ y≤b*p ∧ ε≤|residual p y|

theorem original {a b ε : ℝ} (ha : 0<a) (hb : 0<b) (he : 0<ε) : thin (exceptional a b ε) := by
  classical
  let E := exceptional a b ε
  let y (p : ℕ) := if h : E p then Classical.choose h else a*√(p:ℝ)
  have Y : ∀ᶠ p : ℕ in primes,a*√(p:ℝ)≤y p ∧ y p≤b*p := by
    have grow := tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp top)
    filter_upwards [grow.eventually_gt_atTop (a/b)] with p large
    by_cases h : E p
    · simpa only [y,dif_pos h] using And.intro (Classical.choose_spec h).1 (Classical.choose_spec h).2.1
    · simp only [y,dif_neg h,le_refl,true_and]
      change a/b<√(p:ℝ) at large
      have z := mul_le_mul_of_nonneg_right ((div_lt_iff₀ hb).mp large).le (sqrt_nonneg (p:ℝ))
      nlinarith only [z,congrArg (fun x : ℝ => b*x) (sq_sqrt (Nat.cast_nonneg p))]
  have C := Metric.tendsto_nhds.mp (curve ha hb (Y.mono fun _ v => v.1) (Y.mono fun _ v => v.2)) ε he
  have good : ∀ᶠ p : ℕ in primes,¬E p := by
    filter_upwards [C] with p harm h
    simp only [Real.dist_eq,sub_zero,y,dif_pos h] at harm
    exact (not_le.mpr harm) (Classical.choose_spec h).2.2
  exact mono (show thin (fun p => ¬¬E p) from good) (fun _ _ h => not_not_intro h)

end Arxiv.«2501.03234».ThetaHardyUniformHeightProfile
#print axioms Arxiv.«2501.03234».ThetaHardyUniformHeightProfile.curve
#print axioms Arxiv.«2501.03234».ThetaHardyUniformHeightProfile.original
