import ThetaAtomlessClassLaws

/-! In every reduced dyadic prime class exactly half the residuals fall on
each strict side of their common mean. This includes primes congruent to one modulo eight. -/
namespace Arxiv.«2501.03234».ThetaPrimeResidualMedian
open Filter Topology Set MeasureTheory ThetaProfiniteUnits ThetaPrimeLaw ThetaCharacterPrimeMeans
open ThetaNaturalPrimeMeans ThetaDiagonalConstant ThetaShortConditionalLaw
noncomputable section

theorem halves (B : ℝ) (ν : ProbabilityMeasure ℝ) [NullSingletonClass (ν : Measure ℝ)]
    (symm : reflectedLaw B ν=ν) :
    (ν : Measure ℝ).real (Ioi B)=1/2 ∧ (ν : Measure ℝ).real (Iio B)=1/2 := by
  let μ := (ν : Measure ℝ)
  have same : μ (Ioi B)=μ (Iio B) := by
    calc _ = (reflectedLaw B ν : Measure ℝ) (Ioi B) := by rw [symm]
         _ = μ ((fun x : ℝ => 2*B-x) ⁻¹' Ioi B) := Measure.map_apply (by fun_prop) measurableSet_Ioi
         _ = _ := by congr 1;ext x;change (B < 2*B-x) ↔ x < B;constructor <;> intro h <;> linarith
  have E := congrArg ENNReal.toReal same
  change μ.real (Ioi B)=μ.real (Iio B) at E
  have un := measureReal_union (μ:=μ) (s₁:=Iio B) (s₂:=Ioi B)
    (Set.disjoint_left.mpr fun x h₁ h₂ => (not_lt_of_ge (show x ≤ B from (show x < B from h₁).le)) (show B < x from h₂)) measurableSet_Ioi
  rw [Iio_union_Ioi,probReal_compl_eq_one_sub (measurableSet_singleton B)] at un
  have z : μ.real {B}=0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr (measure_singleton B)
  change μ.real (Ioi B)=1/2 ∧ μ.real (Iio B)=1/2
  constructor <;> linarith only [E,un,z]

theorem original (hAP : ProgressionMangoldt) {k r : ℕ} (hr : r<2^k) (hu : r.Coprime (2^k)) :
    Tendsto (ThetaAtomlessClassLaws.frequency (2^k) r (Ioi diagonalConstant)) atTop (𝓝 (1/2)) ∧
    Tendsto (ThetaAtomlessClassLaws.frequency (2^k) r (Iio diagonalConstant)) atTop (𝓝 (1/2)) := by
  obtain ⟨F,hF⟩ := exists_haar_representative hAP residual_approximable
  let inst : NullSingletonClass (haarLaw F : Measure ℝ) := ThetaAtomlessHaarResidual.original hAP hF
  obtain ⟨hi,lo⟩ := halves diagonalConstant (haarLaw F) (law_symmetric hAP hF)
  have a := ThetaAtomlessClassLaws.sets hAP (by positivity : 0<2^k) hr hu hF
    (E:=Ioi diagonalConstant) measurableSet_Ioi (by rw [frontier_Ioi];exact countable_singleton _)
  have b := ThetaAtomlessClassLaws.sets hAP (by positivity : 0<2^k) hr hu hF
    (E:=Iio diagonalConstant) measurableSet_Iio (by rw [frontier_Iio];exact countable_singleton _)
  rw [ThetaClassResidualLaws.dyadic hAP hr hu hF,hi] at a
  rw [ThetaClassResidualLaws.dyadic hAP hr hu hF,lo] at b
  exact ⟨a,b⟩

#print axioms halves
#print axioms original
end
end Arxiv.«2501.03234».ThetaPrimeResidualMedian
