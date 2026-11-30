import ThetaHardyPowerHeightSplit

/-! Logarithmic normalization for critical and linear heights in the signed profile. -/
noncomputable section
open Filter Real Topology
namespace Arxiv.«2501.03234».ThetaHardyUniformEdgeScale

theorem bounded {l : Filter ℕ} (P : Tendsto id l atTop) {t : ℕ → ℝ} {a b : ℝ} (ha : 0<a)
    (lo : ∀ᶠ p in l,a≤t p) (hi : ∀ᶠ p in l,t p≤b) :
    Tendsto (fun p => log (t p)/log (p:ℝ)) l (𝓝 0) := by
  have D := tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp P)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ((tendsto_const_nhds (x:=log a)).div_atTop D)
    ((tendsto_const_nhds (x:=log b)).div_atTop D)
  · filter_upwards [P.eventually_gt_atTop 1,lo] with p pr h
    exact div_le_div_of_nonneg_right (log_le_log ha h) (log_nonneg (show (1:ℝ)≤p by exact_mod_cast (show 1≤p from pr.le)))
  · filter_upwards [P.eventually_gt_atTop 1,lo,hi] with p pr h r
    exact div_le_div_of_nonneg_right (log_le_log (ha.trans_le h) r) (log_nonneg (show (1:ℝ)≤p by exact_mod_cast (show 1≤p from pr.le)))

theorem critical {l : Filter ℕ} (P : Tendsto id l atTop) {y : ℕ → ℝ} {a b : ℝ} (ha : 0<a)
    (lo : ∀ᶠ p : ℕ in l,a≤y p/√(p:ℝ)) (hi : ∀ᶠ p : ℕ in l,y p/√(p:ℝ)≤b) :
    Tendsto (fun p : ℕ => log ((p:ℝ)/y p)/log (p:ℝ)) l (𝓝 (1/2)) := by
  have h := (bounded P ha lo hi).const_sub (1/2:ℝ)
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [lo,P.eventually_gt_atTop 1] with p l pr
  change 1<p at pr
  have pp : (0:ℝ)<p := Nat.cast_pos.mpr (by omega)
  have rt := sqrt_pos.mpr pp
  have yp := (div_pos_iff_of_pos_right rt).mp (ha.trans_le l)
  have lp := (log_pos (show (1:ℝ)<p by exact_mod_cast pr)).ne'
  change 1/2-log (y p/√(p:ℝ))/log (p:ℝ)=_
  rw [log_div yp.ne' rt.ne',log_sqrt pp.le,log_div pp.ne' yp.ne']
  field_simp [lp]
  ring

lemma dichotomy {ι : Type*} (F : Ultrafilter ι) (f : ι → ℝ) :
    Tendsto f F atTop ∨ ∃ C : ℝ,∀ᶠ i : ι in F,f i≤C := by
  by_cases grow : Tendsto f F atTop
  · exact Or.inl grow
  · rw [tendsto_atTop] at grow
    push Not at grow
    obtain ⟨C,g⟩ := grow
    change ∀ᶠ i in F,f i<C at g
    exact Or.inr ⟨C,g.mono (fun _ h => h.le)⟩

end Arxiv.«2501.03234».ThetaHardyUniformEdgeScale
#print axioms Arxiv.«2501.03234».ThetaHardyUniformEdgeScale.critical
