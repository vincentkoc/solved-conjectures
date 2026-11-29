import ThetaHardySquareRootMass
import ThetaHardyWeightedQuarterTails

/-! Counts give the conditional height law; both signs persist in its first absolute moment. -/
noncomputable section
open Finset Filter Real Topology
namespace Arxiv.«2501.03234».ThetaHardyBoundaryLaw
open ThetaHardyLargeRowMass ThetaHardyThresholdSandwich ThetaHardySignedTailCounts
open ThetaHardySignedTailMass ThetaHardySquareRootMass

theorem pareto {ι : Type*} {l : Filter ι} {p : ι → ℕ}
    (pr : ∀ᶠ i in l,(p i).Prime ∧ p i%2=1) (P : Tendsto p l atTop) {t s : ℝ}
    (ht : 4<t) (hs : 4< s) :
    Tendsto (fun i => ((above (p i) (s*√(p i:ℝ))).card:ℝ)/(above (p i) (t*√(p i:ℝ))).card) l (𝓝 (t/s)) := by
  have T := ThetaHardySquareRootTails.original pr P ht
  have S := ThetaHardySquareRootTails.original pr P hs
  have v : 1/(π^2*s)/(1/(π^2*t))=t/s := by field_simp [Real.pi_ne_zero]
  have tp : 0<t := by linarith
  have q := S.div T (by positivity)
  rw [v] at q
  apply q.congr'
  filter_upwards [P.eventually_gt_atTop 1] with i pi
  have pp : (1:ℝ)<p i := by exact_mod_cast pi
  exact div_div_div_cancel_right₀ (mul_pos (Real.sqrt_pos.mpr (by linarith : 0<(p i:ℝ))) (Real.log_pos pp)).ne' _ _

def fraction (p : ℕ) (y : ℝ) (neg : Bool) := part p y neg/subtotal p y

theorem quarter {ι : Type*} {l : Filter ι} {p : ι → ℕ}
    (pr : ∀ᶠ i in l,(p i).Prime ∧ p i%2=1) (P : Tendsto p l atTop) {t ε : ℝ}
    (ht : 4<t) (he : 0<ε) :
    ∀ᶠ i in l,∀ neg : Bool,1/4-ε<fraction (p i) (t*√(p i:ℝ)) neg ∧
      fraction (p i) (t*√(p i:ℝ)) neg<3/4+ε := by
  let A := 1/(4*π^2)
  let B := (1/4-ε/2)*A
  have a : 0<A := by dsimp [A];positivity
  have small : B<1/(16*π^2) := by
    have w := mul_lt_mul_of_pos_right (show 1/4-ε/2<1/4 by linarith) a
    exact w.trans_eq (show (1/4:ℝ)*A=1/(16*π^2) by dsimp [A];ring)
  have T := ThetaHardySquareRootMass.original pr P ht
  have D := (tendsto_const_nhds (x:=B)).div T a.ne'
  have val : B/A=1/4-ε/2 := mul_div_cancel_right₀ _ a.ne'
  rw [show 1/(4*π^2)=A from rfl,val] at D
  have Q := D.eventually (lt_mem_nhds (show 1/4-ε<1/4-ε/2 by linarith))
  filter_upwards [Q,T.eventually (lt_mem_nhds a),ThetaHardyFullVariations.signed_threshold pr P small,
    lower_height P t,P.eventually_gt_atTop 1] with i rat pos low cmp pi
  let y := t*√(p i:ℝ)
  have L : 0<(log (p i:ℝ))^2 := sq_pos_of_pos (Real.log_pos (show (1:ℝ)<p i by exact_mod_cast pi))
  have n : 0< subtotal (p i) y := (div_pos_iff_of_pos_right L).mp pos
  have below (neg : Bool) : 1/4-ε<fraction (p i) y neg := by
    have inc : aboveSign (p i) (((p i:ℝ)/ThetaHardySquareRootCutoff.cutoff (p i))) neg ⊆ aboveSign (p i) y neg :=
      fun h hh => mem_filter.mpr ⟨(mem_filter.mp hh).1,cmp.trans_lt (mem_filter.mp hh).2⟩
    have le : part (p i) _ neg≤part (p i) y neg := sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => by unfold magnitude;positivity)
    change 1/4-ε<B/(subtotal (p i) y/(log (p i:ℝ))^2) at rat
    rw [div_div_eq_mul_div,lt_div_iff₀ n] at rat
    exact (lt_div_iff₀ n).mpr ((rat.trans (low neg)).trans_le le)
  intro neg
  have y0 : 0≤y := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have total : fraction (p i) y neg+fraction (p i) y (!neg)=1 := by
    unfold fraction
    rw [←add_div,both _ y0,div_self n.ne']
  exact ⟨below neg,by linarith only [total,below (!neg)]⟩

#print axioms pareto
#print axioms quarter
end Arxiv.«2501.03234».ThetaHardyBoundaryLaw
