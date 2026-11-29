import ThetaJointHardyBoxes

/-! Relative frequencies of simultaneous raw-row and original residual intervals on any reduced progression. -/
noncomputable section
open Filter Set Topology MeasureTheory Finset
namespace Arxiv.«2501.03234».ThetaJointHardyFrequencies
open ThetaJointHardyBoxes ThetaJointHardyMomentLaw ThetaFiniteHardyObservables ThetaProfiniteUnits
open ThetaPrimeLaw ThetaNaturalPrimeMeans ThetaCharacterPrimeMeans ThetaPrimeDensity ThetaDyadicLaw
open ThetaSignedHardyPower ThetaHardyPowerFunction ThetaContinuousPrimeObservables

def hits {k : ℕ} (q r : ℕ) (D : Fin k → ℝ) (I : Fin k → Set ℝ) (J : Set ℝ) (X : ℕ) := by
  classical exact (Nat.primesLE X).filter (fun p => p%q=r ∧ (∀ i,moment p (D i)∈I i) ∧ residual p∈J)

def fraction {k : ℕ} (q r : ℕ) (D : Fin k → ℝ) (I : Fin k → Set ℝ) (J : Set ℝ) (X : ℕ) :=
  ((hits q r D I J X).card:ℝ)/((primeSet (fun p => p%q=r) X).card:ℝ)

lemma box_mem {k : ℕ} (r : ℕ) (I : Fin k → Set ℝ) (J : Set ℝ) (z : Space k) :
    z∈box r I J ↔ z.1.1=r ∧ (∀ i,z.1.2 i∈I i) ∧ z.2∈J := by
  simp [ThetaJointHardyBoxes.box,ThetaJointHardyBoxes.residue,constraints,power]

lemma count {k q : ℕ} (r : ℕ) (D : Fin k → ℝ) {I : Fin k → Set ℝ} {J : Set ℝ}
    (hI : ∀ i,MeasurableSet (I i)) (hJ : MeasurableSet J) {X : ℕ} (hX : 2≤X) :
    (ThetaLiftedPrimeMeasures.empirical (values q D) X : Measure (Space k)).real (box r I J)=
      ((hits q r D I J X).card:ℝ)/X.primeCounting := by
  classical
  rw [ThetaLiftedPrimeMeasures.event hX _ (ThetaJointHardyBoxes.measurable r hI hJ)]
  simp [primeMean,hits,Set.indicator,box_mem,values,actual]

theorem limit (hAP : ProgressionMangoldt) {F : G →₁[haar] ℝ} (hF : Represents residual F) {k q r : ℕ}
    (hq : 0<q) (hr : r<q) (hu : r.Coprime q) {D : Fin k → ℝ} (hD : ∀ i,0<D i)
    {I : Fin k → Set ℝ} {J : Set ℝ} (hI : ∀ i,MeasurableSet (I i)) (hJ : MeasurableSet J)
    (cI : ∀ i,(frontier (I i)).Countable) (cJ : (frontier J).Countable) :
    Tendsto (fraction q r D I J) atTop (𝓝 ((q.totient:ℝ)*(distribution q hD F : Measure (Space k)).real (box r I J))) := by
  have h := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    (ThetaJointHardyMomentLaw.limit hAP hF hq hD).1 (boundary hAP hF hD r cI cJ)
  have W := (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp h
  have t : Tendsto (fun X => ((hits q r D I J X).card:ℝ)/X.primeCounting) atTop
      (𝓝 ((distribution q hD F : Measure (Space k)).real (box r I J))) :=
    W.congr' ((eventually_ge_atTop 2).mono fun X hx => count r D hI hJ hx)
  have φ : 0<(q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have L := t.div (class_prime_density hAP hq hu hr) (by positivity)
  have e (a : ℝ) : a/(1/(q.totient:ℝ))=q.totient*a := by field_simp
  rw [e] at L
  apply L.congr'
  filter_upwards [Nat.tendsto_primeCounting.eventually_gt_atTop 0] with X hx
  change (((hits q r D I J X).card:ℝ)/X.primeCounting)/(((primeSet (fun p => p%q=r) X).card:ℝ)/X.primeCounting)=fraction q r D I J X
  unfold fraction
  field_simp [show (X.primeCounting:ℝ)≠0 by positivity]

theorem positive_iff (hAP : ProgressionMangoldt) {F : G →₁[haar] ℝ} (hF : Represents residual F)
    {k q r : ℕ} (hq : 0<q) {D : Fin k → ℝ} (hD : ∀ i,0<D i)
    {I : Fin k → Set ℝ} {J : Set ℝ} (hI : ∀ i,IsOpen (I i)) (hJ : IsOpen J) :
    0<(q.totient:ℝ)*(distribution q hD F : Measure (Space k)).real (box r I J) ↔
      J.Nonempty ∧ ∃ x : G,code q x=r ∧ ∀ i,mark (D i) x∈I i := by
  have φ : 0<(q.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  rw [mul_pos_iff_of_pos_left φ,measureReal_def,ENNReal.toReal_pos_iff]
  simp only [measure_lt_top,and_true]
  rw [show (distribution q hD F : Measure (Space k))=law (model_cont q hD) F from rfl,
    open_mass hAP hF (model_cont q hD) (isOpen_box r hI hJ)]
  constructor
  · rintro ⟨x,y,h⟩
    obtain ⟨a,b,c⟩ := (box_mem r I J _).mp h
    exact ⟨⟨y,c⟩,x,a,b⟩
  · rintro ⟨⟨y,hy⟩,x,hr,hx⟩
    exact ⟨x,y,(box_mem r I J _).mpr ⟨hr,hx,hy⟩⟩

#print axioms limit
#print axioms positive_iff
end Arxiv.«2501.03234».ThetaJointHardyFrequencies
