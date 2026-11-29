import Green53WalshJointFrameLaw
import Green53WalshVectorDistributions
import Green53GaussianOrthants
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # Exact cube proportions and the combined parity readings of Hamming distances -/

open scoped Pointwise

namespace Green53CorrelatedReadings
open Finset Filter Topology MeasureTheory ProbabilityTheory Green53WalshSyndromeCounts Green53SparseFrameReadings
open scoped Classical ENNReal
variable {I J : Type*} [Fintype I] [Fintype J]

theorem frame_score (b:I → V J ≃ₗ[F] V J) (c:I → V J) (h:ℝ) (x:V J) :
    vectorScore (rows b) (fun i r => oneWeight (b i) (c i) r/h) x=jointValue b c h x := by
  ext i
  change (∑ r∈rows b, (oneWeight (b i) (c i) r/h)*(Green51Hadamard.sign (form r x):ℝ))=_
  simp only [div_mul_eq_mul_div,←sum_div,one_projection]
  rfl

theorem frame_law (b:I → V J ≃ₗ[F] V J) (c:I → V J) (h:ℝ) :
    vectorLaw (rows b) (fun i r => oneWeight (b i) (c i) r/h)=jointLaw b c h := by
  have e : vectorScore (rows b) (fun i r => oneWeight (b i) (c i) r/h)=jointValue b c h :=
    funext (frame_score b c h)
  simp only [vectorLaw,jointLaw,e]
  congr! 12 <;> first | rfl | exact Subsingleton.elim _ _

theorem cube_fraction {X E : Type*} [Fintype X] [Nonempty X] [MeasurableSpace E] (f:X → E)
    (U:Set E) [DecidablePred (fun x => f x∈U)] (meas:MeasurableSet U) :
    ((((PMF.uniformOfFintype X).map f).toMeasure U).toReal)=
    ((univ.filter (fun x => f x∈U)).card:ℝ)/(Fintype.card X:ℝ) := by
  classical
  letI : MeasurableSpace X := ⊤
  haveI : MeasurableSingletonClass X := ⟨fun _ => trivial⟩
  rw [←PMF.toMeasure_map _ _ (measurable_of_countable _),Measure.map_apply (measurable_of_countable _) meas,
    PMF.uniformOfFintype,PMF.toMeasure_uniformOfFinset_apply _ _ (Set.to_countable _).measurableSet]
  simp only [ENNReal.toReal_div,ENNReal.toReal_natCast,card_univ,Set.mem_preimage]

theorem real_lower (a:ℕ → ℝ≥0∞) (finite : ∀ n,a n≠⊤) (lb : 0<liminf a atTop) :
    ∃ c:ℝ,0<c ∧ ∀ᶠ n in atTop,c≤(a n).toReal := by
  obtain ⟨b,hb,h⟩ := exists_between lb
  refine ⟨b.toReal,ENNReal.toReal_pos hb.ne' (ne_top_of_lt h),?_⟩
  filter_upwards [eventually_lt_of_lt_liminf h] with n hn
  exact ENNReal.toReal_mono (finite n) hn.le
end Green53CorrelatedReadings

#print axioms Green53CorrelatedReadings.frame_score
#print axioms Green53CorrelatedReadings.frame_law
#print axioms Green53CorrelatedReadings.cube_fraction
#print axioms Green53CorrelatedReadings.real_lower
