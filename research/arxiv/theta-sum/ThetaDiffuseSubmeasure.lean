import ThetaCoupledAtomBound
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-! Finite-set bounds uniformly control the countable atomic part of a real probability measure. -/
namespace Arxiv.«2501.03234».ThetaDiffuseSubmeasure
open Filter Topology MeasureTheory Set
noncomputable section

theorem countable (ν : Measure ℝ) [IsProbabilityMeasure ν] {c : ℝ}
    (H : ∀ s : Finset ℝ,ν.real s+c ≤ 1) {s : Set ℝ} (hs : s.Countable) :
    c ≤ ν.real sᶜ := by
  classical
  rw [measureReal_compl hs.measurableSet,probReal_univ]
  suffices ν.real s+c ≤ 1 by linarith
  rcases s.eq_empty_or_nonempty with rfl|hne
  · simpa using H ∅
  obtain ⟨a,rfl⟩ := hs.exists_eq_range hne
  let u (n : ℕ) := (Finset.range n).image a
  have mono : Monotone (fun n => (u n : Set ℝ)) :=
    fun _ _ h => Finset.image_subset_image (Finset.range_mono h)
  have E : (⋃ n,(u n : Set ℝ))=range a := by
    ext x;simp only [mem_iUnion,u,Finset.mem_coe,Finset.mem_image,Finset.mem_range,mem_range]
    constructor
    · rintro ⟨_,n,_,e⟩;exact ⟨n,e⟩
    · rintro ⟨n,e⟩;exact ⟨n+1,n,by omega,e⟩
  have T := tendsto_measure_iUnion_atTop (μ:=ν) mono
  rw [E] at T
  exact le_of_tendsto' (((ENNReal.continuousAt_toReal (measure_ne_top _ _)).tendsto.comp T).add_const c) (fun n => H (u n))

theorem diffuse (ν : Measure ℝ) [IsProbabilityMeasure ν] {c : ℝ}
    (H : ∀ s : Set ℝ,s.Countable → c ≤ ν.real sᶜ) :
    ∃ μ : Measure ℝ,μ ≤ ν ∧ NullSingletonClass μ ∧ c ≤ μ.real univ := by
  classical
  let A := {x : ℝ | 0 < ν {x}}
  have hA : A.Countable := Measure.countable_meas_pos_of_disjoint_iUnion (fun x : ℝ => measurableSet_singleton x)
    (fun _ _ h => Set.disjoint_singleton.mpr h)
  refine ⟨ν.restrict Aᶜ,Measure.restrict_le_self,⟨?_⟩,?_⟩
  · intro x
    rw [Measure.restrict_apply (measurableSet_singleton x)]
    by_cases hx : x∈A
    · have e : ({x}:Set ℝ) ∩ Aᶜ=∅ := Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton_left.mpr (by simpa using hx))
      rw [e,measure_empty]
    · exact le_antisymm ((measure_mono inter_subset_left).trans (le_of_not_gt hx)) zero_le
  · simpa [Measure.real] using H A hA

#print axioms countable
#print axioms diffuse
end
end Arxiv.«2501.03234».ThetaDiffuseSubmeasure
