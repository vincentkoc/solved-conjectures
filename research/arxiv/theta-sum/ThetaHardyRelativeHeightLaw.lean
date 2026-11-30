import ThetaHardyRelativeCharge
import ThetaHardyUniformHeightProfile

/-! The signed main term is relative to log(p/y), including cutoffs tending to infinity arbitrarily slowly. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyRelativeHeightLaw
open ThetaHardyPrimeDensityFilter
open ThetaHardyPowerHeightIndex (index)
open ThetaHardySignedTailApproximation ThetaHardyThresholdSandwich ThetaHardyFullCharge

def ratio (p : ℕ) (y : ℝ) := signedRows p (above p y)/((p:ℝ)*log ((p:ℝ)/y))

theorem original {y : ℕ → ℝ} {a : ℝ} (ha : 0<a) (lo : ∀ᶠ p : ℕ in ordinary,a*√(p:ℝ)≤y p)
    (V : Tendsto (fun p : ℕ => (p:ℝ)/y p) ordinary atTop) :
    Tendsto (fun p => ratio p (y p)) ordinary (𝓝 (1/2)) := by
  let H p := index p (y p)
  have G : Tendsto H ordinary atTop := tendsto_nat_floor_atTop.comp V
  have cap : ∀ᶠ p : ℕ in ordinary,(H p:ℝ)≤(1/a)*√(p:ℝ) := by
    filter_upwards [lo,odd] with p l pr
    have pp : (0:ℝ)<p := Nat.cast_pos.mpr pr.1.pos
    have rt := sqrt_pos.mpr pp
    have yp := (mul_pos ha rt).trans_le l
    apply (Nat.floor_le (div_nonneg pp.le yp.le)).trans
    rw [div_le_iff₀ yp,div_mul_eq_mul_div,one_mul,div_mul_eq_mul_div,le_div_iff₀ ha]
    nlinarith only [mul_le_mul_of_nonneg_left l rt.le,congrArg (fun x : ℝ => a*x) (sq_sqrt pp.le)]
  have C := ThetaHardyRelativeCharge.original (one_div_pos.mpr ha) G cap
  have floor := ThetaHardyRelativeCharge.floor_ratio V
  apply (tendsto_iff_ultrafilter ..).mpr
  intro F sub
  have pinned := sub.trans ThetaHardyPrimeDensityFilter.refine
  have P := top.mono_left sub
  have V' := V.mono_left sub
  rcases ThetaHardyUniformEdgeScale.dichotomy F (fun p : ℕ => y p/√(p:ℝ)) with Y|⟨D,Y⟩
  · obtain ⟨g,small,_,bin,_⟩ := ThetaHardyUniformMiddleScale.bounds P V' Y
    have err := ThetaHardyPowerHeightSignedTransfer.original (p:=id) (H:=H) (odd.filter_mono sub) g small bin
    have sum := (err.add (C.mono_left sub)).mul (floor.mono_left sub)
    norm_num only [zero_add,mul_one] at sum
    apply sum.congr'
    filter_upwards [odd.filter_mono sub,(G.eventually_gt_atTop 0).filter_mono sub,V'.eventually_gt_atTop 1] with p pr h gV
    have pp : (p:ℝ)≠0 := Nat.cast_ne_zero.mpr pr.1.ne_zero
    have lh : 0<1+log (H p:ℝ) := by linarith only [log_nonneg (show (1:ℝ)≤H p by exact_mod_cast h)]
    change ((signedRows p (above p (y p))-(p:ℝ)*massCharge p (H p))/((p:ℝ)*(1+log (H p:ℝ)))+
      massCharge p (H p)/(1+log (H p:ℝ)))*((1+log (H p:ℝ))/log ((p:ℝ)/y p))=_
    unfold ratio
    change 1<(p:ℝ)/y p at gV
    field_simp [pp,lh.ne',(log_pos gV).ne']
    ring
  · have base : ∀ᶠ p : ℕ in F,a≤y p/√(p:ℝ) := by
      filter_upwards [lo.filter_mono sub,odd.filter_mono sub] with p l pr
      exact (le_div_iff₀ (sqrt_pos.mpr (Nat.cast_pos.mpr pr.1.pos))).mpr l
    have residual := ThetaHardyUniformEdges.critical pinned ha base Y
    have lg := ThetaHardyUniformEdgeScale.critical P ha base Y
    have Z := ((residual.div lg (by norm_num : (1/2:ℝ)≠0)).add_const (1/2:ℝ))
    norm_num only [zero_div,zero_add] at Z
    apply Z.congr'
    filter_upwards [odd.filter_mono sub,V'.eventually_gt_atTop 1] with p pr large
    have lp := (log_pos (show (1:ℝ)<p by exact_mod_cast pr.1.one_lt)).ne'
    have lv := (log_pos large).ne'
    change ThetaHardyUniformMiddleLaw.residual p (y p)/(log ((p:ℝ)/y p)/log p)+1/2=_
    unfold ThetaHardyUniformMiddleLaw.residual ratio
    field_simp [lp,lv,Nat.cast_ne_zero.mpr pr.1.ne_zero]
    ring

end Arxiv.«2501.03234».ThetaHardyRelativeHeightLaw
#print axioms Arxiv.«2501.03234».ThetaHardyRelativeHeightLaw.original
