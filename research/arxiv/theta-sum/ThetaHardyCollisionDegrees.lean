import ThetaHardyProfileZeros
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.DiscreteSubset

/-! Collision probability of the signed Hardy mark vanishes along punctured degree neighborhoods. -/
noncomputable section
open MeasureTheory Filter Topology Set
namespace Arxiv.«2501.03234».ThetaHardyCollisionDegrees
open ThetaHardyPowerFunction ThetaHardyProfileZeros ThetaProfiniteUnits

def equalValues (d : ℝ) := {z : G×G | mark d z.1=mark d z.2}
def collision (d : ℝ) := (haar.prod haar).real (equalValues d)
def indicator (d : ℝ) := (equalValues d).indicator (fun _ => (1:ℝ))

lemma meas {d : ℝ} (hd : 0<d) : MeasurableSet (equalValues d) :=
  measurableSet_eq_fun ((continuous_mark hd).measurable.comp measurable_fst)
    ((continuous_mark hd).measurable.comp measurable_snd)

lemma int_eq {d : ℝ} (hd : 0<d) : (∫ z,indicator d z ∂haar.prod haar)=collision d :=
  integral_indicator_one (meas hd)

theorem punctured_limit {d : ℝ} (hd : 0<d) : Tendsto collision (𝓝[≠] d) (𝓝 0) := by
  have pos : ∀ᶠ t in 𝓝[≠] d, 0<t := (lt_mem_nhds hd).filter_mono nhdsWithin_le_nhds
  have h := tendsto_integral_filter_of_dominated_convergence (μ:=haar.prod haar)
    (l:=𝓝[≠] d) (F:=indicator) (f:=fun _ => (0:ℝ)) (fun _ => (1:ℝ))
    (pos.mono fun t ht => (measurable_const.indicator (meas ht)).aestronglyMeasurable)
    (Eventually.of_forall fun t => Eventually.of_forall fun z => by
      by_cases h : z∈equalValues t <;> simp [indicator,h])
    (integrable_const _) (by
      filter_upwards [almost_sure hd] with z hz
      apply tendsto_const_nhds.congr'
      filter_upwards [hz] with t ht
      change 0=(equalValues t).indicator _ z
      simp [show z∉equalValues t from ht])
  simp only [integral_zero] at h
  exact h.congr' (pos.mono fun _ ht => int_eq ht)

def large (ε : ℝ) := {d : ℝ | 0<d ∧ ε≤collision d}

theorem finite_on_compact {K : Set ℝ} (hK : IsCompact K) (hpos : K ⊆ Ioi 0)
    {ε : ℝ} (hε : 0<ε) : (K ∩ large ε).Finite := by
  by_contra hi
  obtain ⟨d,hd,acc⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hi hK inter_subset_left
  have small := (punctured_limit (hpos hd)).eventually_lt_const hε
  obtain ⟨t,ht,hl⟩ := ((accPt_iff_frequently_nhdsNE.mp acc).and_eventually small).exists
  exact (not_le.mpr hl) ht.2.2

theorem countable_large {ε : ℝ} (hε : 0<ε) : (large ε).Countable := by
  apply IsLindelof.of_coe.countable_of_isDiscrete
  rw [isDiscrete_iff_nhdsNE]
  intro d hd
  rw [← disjoint_iff,disjoint_principal_right]
  filter_upwards [(punctured_limit hd.1).eventually_lt_const hε] with t ht
  exact fun h => (not_le.mpr ht) h.2

theorem exceptional_countable : {d : ℝ | 0<d ∧ 0<collision d}.Countable := by
  apply (Set.countable_iUnion (fun n : ℕ => countable_large (show 0<(1:ℝ)/(n+1) by positivity))).mono
  intro d hd
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hd.2
  exact mem_iUnion.mpr ⟨n,hd.1,hn.le⟩

theorem singleton_sq (d t : ℝ) :
    (haar.real (mark d ⁻¹' {t}))^2 ≤ collision d := by
  rw [sq,← measureReal_prod_prod]
  apply measureReal_mono
  · intro z hz
    exact hz.1.trans hz.2.symm
  · exact measure_ne_top _ _

#print axioms punctured_limit
#print axioms finite_on_compact
#print axioms exceptional_countable
#print axioms singleton_sq
end Arxiv.«2501.03234».ThetaHardyCollisionDegrees
