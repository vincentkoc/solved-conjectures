import Green51CriticalMarkIndicators
import Green51SumsetMultiplicityBound

/-! # The second-order log count tracks the actual flat occurrence -/

open scoped Pointwise

namespace Green51AffineCountConcentration
open Finset Filter Real Green53BasisHoles Green51FlatMultiplicityLaw Green51FixedCodimensionFlats Green51GrowingOmissionLaw Green51OmissionHyperplaneWindow Green51ConditionalPlaneRanks
open scoped Classical Pointwise Topology

noncomputable def markFailure (n r : ℕ) (p c δ : ℝ) := prob p (univ : Finset (Cube (n+2)))
  (fun A => δ≤|markedGap (contained r A) (graphMean (n+2-r) r (vacancies A)) c|)

theorem model_eq {n r : ℕ} (room : r< n+2) (p c δ : ℝ) : markFailure n r p c δ=
    tracking n p (fun D => δ≤|markedGap (tally r D) (graphMean (n+2-r) r D.card) c|) := by
  apply expect_congr_on
  intro A _
  let D := (sites n)∩(A+A)ᶜ
  have hD : ((univ.erase 0)∩(A+A)ᶜ : Finset (Cube (n+2)))=D := by ext x;simp [D,sites]
  have hZ : contained r A=tally r D := by simpa only [hD] using contained_eq room A
  have hK : vacancies A=D.card := congrArg Finset.card hD
  have h : (δ≤|markedGap (contained r A) (graphMean (n+2-r) r (vacancies A)) c|) ↔
      δ≤|markedGap (tally r D) (graphMean (n+2-r) r D.card) c| := by rw [hZ,hK]
  by_cases hit : δ≤|markedGap (tally r D) (graphMean (n+2-r) r D.card) c|
  · exact (if_pos (h.mpr hit)).trans (if_pos hit).symm
  · exact (if_neg (h.not.mpr hit)).trans (if_neg hit).symm

theorem log_shift (z : ℕ) (s c v : ℝ) : |markedGap z s c|≤|markedGap z s v|+|log v-log c| := by
  by_cases h : 0< z
  · simp only [markedGap,if_pos h]
    calc
      _ = |(log (1+(z:ℝ))-log (max 1 s)-log v)+(log v-log c)| := congrArg abs (by ring)
      _ ≤ _ := abs_add_le _ _
  · simp only [markedGap,if_neg h,sub_zero]
    exact le_add_of_nonneg_right (abs_nonneg _)

theorem drift {r : ℕ} (hr : 0< r) :
    Tendsto (fun n : ℕ => |log (carrierScale (n+2-r) r)-log (limitingScale r)|) atTop (𝓝 0) := by
  have idx : Tendsto (fun n : ℕ => n+2-r) atTop atTop := by
    rw [tendsto_atTop]
    intro j
    filter_upwards [eventually_ge_atTop (j+r)] with n h
    omega
  have pos : 0< limitingScale r := div_pos (by positivity) (by exact_mod_cast output_card_pos r)
  have l := (continuousAt_log pos.ne').tendsto.comp ((scale_limit hr).comp idx)
  simpa only [sub_self,abs_zero,Function.comp_def] using (l.sub (tendsto_const_nhds (x:=log (limitingScale r)))).abs

theorem fixed_mark {r : ℕ} (hr : 0< r) (p : ℕ → Set.Icc (0:ℝ) 1) {x δ : ℝ} (dp : 0<δ)
    (center : Tendsto (fun n => (hole_mean n (p n)-flatTarget r n)/sqrt (flatTarget r n)) atTop (𝓝 x)) :
    Tendsto (fun n => markFailure n r (p n) (limitingScale r) δ) atTop (𝓝 0) := by
  have half : 0<δ/2 := by linarith
  have m := marked_model hr p half center
  apply squeeze_zero' (Eventually.of_forall fun n => (prob_unit (p n).2.1 (p n).2.2 _ _).1) _ m
  filter_upwards [eventually_ge_atTop r,(drift hr).eventually (gt_mem_nhds half)] with n room gap
  rw [←model_eq (by omega : r< n+2)]
  apply prob_mono (p n).2.1 (p n).2.2
  intro A _ h
  have b := log_shift (contained r A) (graphMean (n+2-r) r (vacancies A)) (limitingScale r) (carrierScale (n+2-r) r)
  change |log (carrierScale (n+2-r) r)-log (limitingScale r)|<δ/2 at gap
  change δ≤_ at h
  linarith

end Green51AffineCountConcentration

#print axioms Green51AffineCountConcentration.model_eq
#print axioms Green51AffineCountConcentration.log_shift
#print axioms Green51AffineCountConcentration.drift
#print axioms Green51AffineCountConcentration.fixed_mark
