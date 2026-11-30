import ThetaHardyRelativeHeightLaw

/-! Uniform relative signed mass for all heights above a square-root multiple whose reciprocal cutoff escapes. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyEscapingHeight
open ThetaHardyPrimeDensityFilter
open ThetaHardyRelativeHeightLaw (ratio)
open ThetaHardySignedTailApproximation ThetaHardyThresholdSandwich

def exceptional (a ε : ℝ) (A : ℕ → ℝ) (p : ℕ) := ∃ y : ℝ,
    a*√(p:ℝ)≤y ∧ A p≤(p:ℝ)/y ∧ ε≤|ratio p y-1/2|

theorem original {a ε : ℝ} (ha : 0<a) (he : 0<ε) {A : ℕ → ℝ} (G : Tendsto A ordinary atTop) :
    zeroDensity (exceptional a ε A) := by
  classical
  let E := exceptional a ε A
  let y (p : ℕ) := if h : E p then Classical.choose h else a*√(p:ℝ)
  have lo : ∀ᶠ p : ℕ in ordinary,a*√(p:ℝ)≤y p := Eventually.of_forall (fun p => by
    by_cases h : E p
    · simpa only [y,dif_pos h] using (Classical.choose_spec h).1
    · simp only [y,dif_neg h,le_refl])
  have sqrtG := tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp top)
  have V : Tendsto (fun p : ℕ => (p:ℝ)/y p) ordinary atTop := by
    apply tendsto_atTop.mpr
    intro z
    filter_upwards [G.eventually_ge_atTop z,sqrtG.eventually_ge_atTop (z*a),odd] with p ag large pr
    by_cases h : E p
    · exact ag.trans (by simpa only [y,dif_pos h] using (Classical.choose_spec h).2.1)
    · have pp := (Nat.cast_pos.mpr pr.1.pos : (0:ℝ)<p)
      have rt := sqrt_pos.mpr pp
      simp only [y,dif_neg h]
      rw [le_div_iff₀ (mul_pos ha rt)]
      change z*a≤√(p:ℝ) at large
      nlinarith only [mul_le_mul_of_nonneg_right large rt.le,sq_sqrt pp.le]
  have R := Metric.tendsto_nhds.mp (ThetaHardyRelativeHeightLaw.original ha lo V) ε he
  have fine : ∀ᶠ p : ℕ in ordinary,¬E p := by
    filter_upwards [R] with p val h
    rw [Real.dist_eq] at val
    simp only [y,dif_pos h] at val
    exact (not_le.mpr val) (Classical.choose_spec h).2.2
  exact mono (show zeroDensity (fun p => ¬¬E p) from fine) (fun _ _ h => not_not_intro h)

theorem positive {a : ℝ} (ha : 0<a) {A : ℕ → ℝ} (G : Tendsto A ordinary atTop) :
    ∀ᶠ p : ℕ in ordinary,∀ y : ℝ,a*√(p:ℝ)≤y → A p≤(p:ℝ)/y →
      (p:ℝ)*log ((p:ℝ)/y)/4< signedRows p (above p y) := by
  have fine : ∀ᶠ p : ℕ in ordinary,¬exceptional a (1/4) A p :=
    show zeroDensity _ from mono (original ha (by norm_num : (0:ℝ)<1/4) G) (fun _ _ h => Classical.not_not.mp h)
  filter_upwards [fine,G.eventually_gt_atTop 1,odd] with p ok gr pr y lo cut
  have M := lt_of_not_ge (fun h => ok ⟨y,lo,cut,h⟩)
  have pos := mul_pos (Nat.cast_pos.mpr pr.1.pos : (0:ℝ)<p) (log_pos (gr.trans_le cut))
  have cmp : (1/4:ℝ)<ratio p y := by linarith only [(abs_lt.mp M).1]
  have q := (lt_div_iff₀ pos).mp cmp
  linarith only [q]

end Arxiv.«2501.03234».ThetaHardyEscapingHeight
#print axioms Arxiv.«2501.03234».ThetaHardyEscapingHeight.original
#print axioms Arxiv.«2501.03234».ThetaHardyEscapingHeight.positive
