import ThetaHardyRelativeCutoffCount

/-! Relative cancellation at every moving reciprocal cutoff that escapes to infinity in prime density. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyRelativeMovingCutoff
open ThetaHardyPrimeDensityFilter
open ThetaHardyLabelMoment (weighted)
open ThetaPrimeDensity (primeSet)
open ThetaHardyPrimeExceptionFilter (mem)

lemma cover {P Q R : ℕ → Prop} (sub : ∀ n,n.Prime → P n → Q n ∨ R n) (X : ℕ) :
    ((primeSet P X).card:ℝ)/Nat.primeCounting X≤((primeSet Q X).card:ℝ)/Nat.primeCounting X+
      ((primeSet R X).card:ℝ)/Nat.primeCounting X := by
  have inc : primeSet P X⊆primeSet Q X ∪ primeSet R X := by
    intro p h
    obtain ⟨le,pr,y⟩ := mem.mp h
    rcases sub p pr y with left|right
    · exact mem_union_left _ (mem.mpr ⟨le,pr,left⟩)
    · exact mem_union_right _ (mem.mpr ⟨le,pr,right⟩)
  rw [←add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast (card_le_card inc).trans (card_union_le ..)

theorem exceptional {B ε : ℝ} (b : 0<B) (e : 0<ε) {A : ℕ → ℕ} (grow : Tendsto A ordinary atTop) :
    zeroDensity (fun p => ThetaHardyRelativeCutoffCount.exceptional B ε (A p) p) := by
  obtain ⟨C,c,counts⟩ := ThetaHardyRelativeCutoffCount.original e b
  apply Metric.tendsto_nhds.mpr
  intro δ d
  obtain ⟨J,j⟩ := exists_nat_gt (max 1 (4*C/δ))
  have pos : (0:ℝ)<J := zero_lt_one.trans ((le_max_left ..).trans_lt j)
  have jc : C*(1/(J:ℝ))<δ/4 := by
    have z := (div_lt_iff₀ d).mp ((le_max_right ..).trans_lt j)
    rw [←div_eq_mul_one_div,div_lt_iff₀ pos];linarith
  obtain ⟨L,count⟩ := counts J (by exact_mod_cast pos)
  have short : zeroDensity (fun p => ¬L≤A p) := grow.eventually_ge_atTop L
  have small := Metric.tendsto_nhds.mp short (δ/4) (by positivity)
  have M := ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp ThetaHardyRelativeCutoffCount.index_grows).atTop_add
    (tendsto_const_nhds (x:=(1:ℝ)))
  have dec := ((tendsto_const_nhds (x:=C)).div_atTop M).eventually_lt_const (by linarith : 0<δ/4)
  filter_upwards [count,small,dec] with X bound early late
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at early ⊢
  have union := cover (P:=fun p => ThetaHardyRelativeCutoffCount.exceptional B ε (A p) p)
    (Q:=fun p => ¬L≤A p) (R:=ThetaHardyRelativeCutoffCount.exceptional B ε L) (fun n _ hit => by
      by_cases h : L≤A n
      · obtain ⟨H,m,cap,bad⟩ := hit
        exact Or.inr ⟨H,h.trans m,cap,bad⟩
      · exact Or.inl h) X
  change C/((Nat.log 4 X:ℝ)+1)<δ/4 at late
  rw [mul_add,←div_eq_mul_one_div C,←div_eq_mul_one_div C] at bound
  rw [←div_eq_mul_one_div] at jc
  exact union.trans_lt ((add_lt_add early (bound.trans_lt (add_lt_add jc late))).trans (by linarith only [d]))

theorem original {B : ℝ} (b : 0<B) {H : ℕ → ℕ} (grow : Tendsto H ordinary atTop)
    (cap : ∀ᶠ p in ordinary,(H p:ℝ)≤B*√(p:ℝ)) :
    Tendsto (fun p => weighted (H p) (H p) p/(1+log (H p:ℝ))) ordinary (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε e
  have good : ∀ᶠ p in ordinary,¬ThetaHardyRelativeCutoffCount.exceptional B ε (H p) p :=
    show zeroDensity _ from mono (exceptional b e grow) (fun _ _ h => Classical.not_not.mp h)
  filter_upwards [good,cap,grow.eventually_gt_atTop 0] with p ok c pos
  have lg := log_nonneg (show (1:ℝ)≤H p by exact_mod_cast pos)
  rw [Real.dist_eq,sub_zero,abs_div,abs_of_pos (by linarith : 0<1+log (H p:ℝ)),div_lt_iff₀ (by linarith)]
  exact lt_of_not_ge fun h => ok ⟨H p,le_rfl,c,h⟩

end Arxiv.«2501.03234».ThetaHardyRelativeMovingCutoff
#print axioms Arxiv.«2501.03234».ThetaHardyRelativeMovingCutoff.exceptional
#print axioms Arxiv.«2501.03234».ThetaHardyRelativeMovingCutoff.original
