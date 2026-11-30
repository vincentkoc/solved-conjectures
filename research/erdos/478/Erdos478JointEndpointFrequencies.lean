import Erdos478FiniteSupportTestLimits
import Erdos478PoissonEndpointTotals
import Erdos478RelativePrimeShortfalls

/-! Actual endpoint vectors have finite support, and their coordinate sum
eventually counts distinct upper factorial indices throughout the host interval. -/

namespace Erdos478.JointPoisson
open Finset Filter Topology MeasureTheory StoppedGaps SolvableConditioning
  SplittingDensity GapBands GapSieve GapDensity
open scoped Classical
noncomputable section

def endpointVector (f : Schedule) (T p : ℕ) : Counts T := fun i ↦ (endpoints (f i.val).val p).card

theorem endpoint_range (f : Schedule) (T : ℕ) :
    ∃ R : Finset (Counts T), ∀ p, p.Prime → endpointVector f T p ∈ R := by
  let bound (i : Fin T) := max (f i.val).val (cutoff (f i.val).val)
  refine ⟨Fintype.piFinset (fun i : Fin T ↦ range (bound i+1)), ?_⟩
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  apply Fintype.mem_piFinset.mpr
  intro i
  apply mem_range.mpr
  let k := (f i.val).val
  by_cases h : cutoff k<p
  · exact Nat.lt_succ_of_le ((endpoint_bound (f i.val).property.two_le h).trans (le_max_left ..))
  · have hcard : (endpoints k p).card ≤ p := by
      refine (card_filter_le _ _).trans ?_
      rw [Nat.card_Ico]
      omega
    exact Nat.lt_succ_of_le ((hcard.trans (le_of_not_gt h)).trans (le_max_right ..))

theorem eventual_distinct_total (f : Schedule) (T : ℕ) (ord : ordered f T) :
    ∃ M : ℕ, ∀ p>M,p.Prime → (joined (window f T) p).card=total (endpointVector f T p) := by
  obtain ⟨M,hm⟩ := all_subfamilies_exact (window f T)
  refine ⟨M, fun p hp pp ↦ ?_⟩
  rw [hm p hp pp _ (le_refl _), window, sum_image (ordered_injective ord (le_refl T))]
  exact (Fin.sum_univ_eq_sum_range (fun i ↦ (endpoints (f i).val p).card) T).symm

/-- A common cutoff for all tests of the observed endpoint vector. -/
theorem uniform_vector_cutoff (f : Schedule) (T : ℕ) (G : ℕ → Prop) (c : ℝ)
    (lim : ∀ E : Set (Counts T), ∃ d : ℝ, |d-(productLaw T).real E|≤c ∧
      Tendsto (fun X ↦ relative X G (fun p ↦ endpointVector f T p∈E)) atTop (𝓝 d))
    {ε : ℝ} (pos : 0<ε) :
    ∀ᶠ X : ℕ in atTop, ∀ E : Set (Counts T),
      |relative X G (fun p ↦ endpointVector f T p∈E)-(productLaw T).real E|<c+ε := by
  obtain ⟨R,hr⟩ := endpoint_range f T
  apply finite_support_uniform R _ _ _ _ c lim pos
  · intro E F sub
    unfold productLaw
    exact measureReal_mono sub
  · intro X E F same
    apply le_antisymm
    · exact relative_mono_on X G (fun p pp _ he ↦ (same _ (hr p pp)).mp he)
    · exact relative_mono_on X G (fun p pp _ he ↦ (same _ (hr p pp)).mpr he)

theorem joined_range (f : Schedule) (T : ℕ) (ord : ordered f T) :
    ∃ R : Finset ℕ, ∀ p, p.Prime → (joined (window f T) p).card∈R := by
  obtain ⟨D,hd⟩ := endpoint_range f T
  obtain ⟨M,hm⟩ := eventual_distinct_total f T ord
  refine ⟨range (M+1) ∪ D.image total, fun p pp ↦ ?_⟩
  by_cases h : M<p
  · rw [hm p h pp]
    exact mem_union_right _ (mem_image_of_mem total (hd p pp))
  · have bound := joined_deficit (window f T) p
    exact mem_union_left _ (mem_range.mpr (by omega))

theorem transfer_relative (pit : DegreeOnePrimeIdealTheorem) (G P Q : ℕ → Prop)
    {c d : ℝ} (pos : 0<c) (hg : Tendsto (fun X ↦ fraction X G) atTop (𝓝 c))
    (hq : Tendsto (fun X ↦ relative X G Q) atTop (𝓝 d))
    (M : ℕ) (agree : ∀ p,M<p → p.Prime → (P p ↔ Q p)) :
    Tendsto (fun X ↦ relative X G P) atTop (𝓝 d) := by
  have hz := finite_change_fraction pit (fun p ↦ G p ∧ P p) (fun p ↦ G p ∧ Q p) M
    (fun p hp pp ↦ and_congr_right (fun _ ↦ agree p hp pp))
  have h := hz.div hg pos.ne'
  have diff : Tendsto (fun X ↦ relative X G P-relative X G Q) atTop (𝓝 0) := by
    rw [zero_div] at h
    exact h.congr (fun X ↦ sub_div ..)
  simpa only [sub_add_cancel,zero_add] using diff.add hq

theorem uniform_joined_cutoff (f : Schedule) (T : ℕ) (ord : ordered f T) (G : ℕ → Prop) (c : ℝ)
    (lim : ∀ E : Set ℕ, ∃ d : ℝ, |d-(ProbabilityTheory.poissonMeasure T).real E|≤c ∧
      Tendsto (fun X ↦ relative X G (fun p ↦ (joined (window f T) p).card∈E)) atTop (𝓝 d))
    {ε : ℝ} (pos : 0<ε) :
    ∀ᶠ X : ℕ in atTop, ∀ E : Set ℕ,
      |relative X G (fun p ↦ (joined (window f T) p).card∈E)-(ProbabilityTheory.poissonMeasure T).real E|<c+ε := by
  obtain ⟨R,hr⟩ := joined_range f T ord
  apply finite_support_uniform R _ _ _ _ c lim pos
  · exact fun _ _ h ↦ measureReal_mono h
  · intro X E F same
    exact le_antisymm (relative_mono_on X G (fun p pp _ he ↦ (same _ (hr p pp)).mp he))
      (relative_mono_on X G (fun p pp _ he ↦ (same _ (hr p pp)).mpr he))

#print axioms joined_range
#print axioms transfer_relative
#print axioms uniform_joined_cutoff

#print axioms endpoint_range
#print axioms eventual_distinct_total
#print axioms uniform_vector_cutoff
end
end Erdos478.JointPoisson
