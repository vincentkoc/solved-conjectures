import ThetaAtomlessClassLaws

/-! The joint mass of a fixed unit class and a continuity set of the original residual. -/
noncomputable section
open Filter Topology Set MeasureTheory Finset
namespace Arxiv.«2501.03234».ThetaResidualClassTestMass
open ThetaConditionalHaar ThetaPrimeLaw ThetaNaturalPrimeMeans ThetaCharacterPrimeMeans ThetaShortConditionalLaw
open ThetaPrimeDensity ThetaDyadicLaw ThetaProfiniteUnits

def test (q r : ℕ) (E : Set ℝ) (p : ℕ) : ℝ := by
  classical exact if p%q=r ∧ residual p∈E then 1 else 0

lemma factor {q r X : ℕ} (E : Set ℝ) (h : (primeSet (fun p => p%q=r) X).Nonempty) :
    primeMean (test q r E) X=((primeSet (fun p => p%q=r) X).card:ℝ)/X.primeCounting *
      ThetaAtomlessClassLaws.frequency q r E X := by
  classical
  let A := primeSet (fun p => p%q=r) X
  have ha : (A.card:ℝ)≠0 := Nat.cast_ne_zero.mpr (card_pos.mpr h).ne'
  have e : (∑ p ∈ Nat.primesLE X,test q r E p)=((A.filter (fun p => residual p∈E)).card:ℝ) := by
    simp [test,A,primeSet,filter_filter]
    congr 1
    ext x
    simp
  change (∑ p ∈ Nat.primesLE X,test q r E p)/(X.primeCounting:ℝ)=(A.card:ℝ)/X.primeCounting *
    (((A.filter (fun p => residual p∈E)).card:ℝ)/A.card)
  rw [e]
  field_simp [ha]

theorem limit (hAP : ProgressionMangoldt) {q r : ℕ} (hq : 0<q) (hr : r<q) (hu : r.Coprime q)
    {F : G →₁[haar] ℝ} (hF : Represents residual F) {E : Set ℝ} (hm : MeasurableSet E)
    (hc : (frontier E).Countable) :
    Tendsto (primeMean (test q r E)) atTop
      (𝓝 (haar.real (fibre q r)*(law F (positive hAP hq hr hu) : Measure ℝ).real E)) := by
  rw [ThetaConditionalHaar.mass hAP hq hr hu]
  apply ((class_prime_density hAP hq hu hr).mul (ThetaAtomlessClassLaws.sets hAP hq hr hu hF hm hc)).congr'
  filter_upwards [class_nonempty hAP hq hu hr] with X hx
  exact (factor E hx).symm

#print axioms limit
end Arxiv.«2501.03234».ThetaResidualClassTestMass
