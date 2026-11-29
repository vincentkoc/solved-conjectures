import ThetaSmoothPredictionErrors

/-! A limiting strictly increasing error CDF forces a strictly positive mean square at fixed degree. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory
namespace Arxiv.«2501.03234».ThetaPositivePredictionRisk
open ThetaSmoothPredictionErrors ThetaDyadicLaw ThetaPrimeDensity

lemma count (q r : ℕ) (f : ℕ → ℝ) (X : ℕ) :
    frequency q r f (Ioc 1 2) X≤progressionMean q r (fun p => f p^2) X := by
  classical
  let s := primeSet (fun n => n%q=r) X
  have h (p : ℕ) : (if f p∈Ioc 1 2 then (1:ℝ) else 0)≤f p^2 := by
    by_cases a : f p∈Ioc 1 2
    · rw [if_pos a];nlinarith only [a.1,sq_nonneg (f p-1)]
    · rw [if_neg a];exact sq_nonneg _
  have B := Finset.sum_le_sum (s:=s) (fun p _ => h p)
  simp only [Finset.sum_boole] at B
  unfold frequency progressionMean
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  dsimp only [s] at B
  convert B using 1
  congr 2
  ext
  simp

theorem positive {q r : ℕ} {f : ℕ → ℝ} {ν : ProbabilityMeasure ℝ} (H : classLaw q r f ν)
    {v : ℝ} (h : Tendsto (progressionMean q r (fun p => f p^2)) atTop (𝓝 v)) : 0<v := by
  obtain ⟨_,_,_,mono,sets⟩ := H
  have b : (frontier (Ioc (1:ℝ) 2)).Countable := by
    rw [frontier_Ioc (by norm_num : (1:ℝ)<2)];exact (countable_singleton _).insert _
  have m : 0<(ν : Measure ℝ) (Ioc 1 2) := by
    rw [←measure_cdf (ν : Measure ℝ),(cdf (ν : Measure ℝ)).measure_Ioc]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (mono (by norm_num)))
  exact (ENNReal.toReal_pos m.ne' (measure_ne_top _ _)).trans_le
    (le_of_tendsto_of_tendsto' (sets _ measurableSet_Ioc b) h (count q r f))

#print axioms positive
end Arxiv.«2501.03234».ThetaPositivePredictionRisk
