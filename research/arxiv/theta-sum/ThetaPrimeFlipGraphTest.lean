import ThetaPrimeFlipEventStability

/-! Moving witnesses have vanishing integral on an event where the residual flip is subcritical. -/
noncomputable section
open Filter Topology Set MeasureTheory
namespace Arxiv.«2501.03234».ThetaPrimeFlipGraphTest
open ThetaHaarEventApproximation ThetaProfiniteUnits ThetaPrimeCoordinateFlip ThetaPrimeCoordinateCoupling
open ThetaPrimeLaw ThetaNaturalPrimeMeans ThetaCharacterPrimeMeans ThetaPrimeAmplitudeLimit
open ThetaConductorPolynomials ThetaMovingPrimeProducts ThetaUniformAtomTests

theorem vanish (hAP : ProgressionMangoldt) {F : G →₁[haar] ℝ} (hF : Represents residual F)
    (P : Poly) {A : Set G} (hA : MeasurableSet A)
    (small : ∀ ε : ℝ,0<ε → ∀ᶠ p : ℕ in primes,∀ x∈A,translation p*x∈A → |product F P p x|≤ε) :
    Tendsto (fun p => ∫ x,flag A x*product F P p x ∂haar) primes (𝓝 0) := by
  classical
  obtain ⟨B,hB,bd⟩ := ThetaMovingPrimeProducts.bounded hAP hF P
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have epos : 0<ε/3 := by positivity
  obtain ⟨δ,hd,V⟩ := ThetaAtomDepartureTest.modulus hB epos
  filter_upwards [bd,small _ epos,ThetaPrimeFlipEventStability.original hA hd] with p H N L
  let U := product F P p
  let t := translation p
  let E := A ∩ (fun x => t*x) ⁻¹' A
  have mE : MeasurableSet E := hA.inter ((measurable_const_mul t) hA)
  have mu : Measurable U := product_measurable ..
  have I : Integrable U haar := first mu H.1
  have W (S : Set G) (mS : MeasurableSet S) : Integrable (fun x => flag S x*U x) haar :=
    I.bdd_mul (ThetaHaarEventApproximation.measurable mS).aestronglyMeasurable (Eventually.of_forall fun x =>
      (Real.norm_eq_abs _).trans_le ((abs_of_nonneg (bounds S x).1).le.trans (bounds S x).2))
  have pt (x : G) : |flag A x-flag E x|≤1 ∧ |flag A x-flag E x|≤|flag A x-flag A (t*x)| := by
    by_cases a : x∈A <;> by_cases b : t*x∈A <;> simp [E,flag,a,b]
  have ed : (∫ x,|flag A x-flag E x| ∂haar)≤δ := by
    apply le_trans _ L
    apply integral_mono ((ThetaHaarEventApproximation.integrable hA).sub (ThetaHaarEventApproximation.integrable mE)).abs
      ((ThetaHaarEventApproximation.integrable hA).sub ((measurePreserving_mul_left haar t).integrable_comp_of_integrable (ThetaHaarEventApproximation.integrable hA))).abs
      (fun x => (pt x).2)
  have D := V U (fun x => flag A x-flag E x) mu
    ((ThetaHaarEventApproximation.measurable hA).sub (ThetaHaarEventApproximation.measurable mE))
    (fun x => (pt x).1) H.1 H.2 ed
  have J : |∫ x,flag E x*U x ∂haar|≤ε/3 := by
    apply (abs_integral_le_integral_abs ..).trans
    calc _ ≤ ∫ _ : G,ε/3 ∂haar := by
           apply integral_mono (W E mE).abs (integrable_const _)
           intro x
           by_cases hx : x∈E
           · simpa only [flag,Set.indicator_of_mem hx,one_mul] using N x hx.1 hx.2
           · simp only [flag,Set.indicator_of_notMem hx,zero_mul,abs_zero];exact epos.le
         _ = _ := by simp
  simp_rw [sub_mul] at D
  rw [integral_sub (W A hA) (W E mE)] at D
  rw [Real.dist_eq,sub_zero,abs_lt]
  constructor <;> linarith only [(abs_le.mp D).1,(abs_le.mp D).2,(abs_le.mp J).1,(abs_le.mp J).2,he]

#print axioms vanish
end Arxiv.«2501.03234».ThetaPrimeFlipGraphTest
