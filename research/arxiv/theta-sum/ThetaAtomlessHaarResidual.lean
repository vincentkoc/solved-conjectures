import ThetaAtomDepartureTest

/-! Every singleton has zero mass under the Haar representative of the signed prime residual. -/
namespace Arxiv.«2501.03234».ThetaAtomlessHaarResidual
open Filter Topology Set MeasureTheory ThetaProfiniteUnits ThetaPrimeLaw ThetaNaturalPrimeMeans
open ThetaCharacterPrimeMeans ThetaConductorPolynomials ThetaPrimeAmplitudeLimit ThetaMovingPrimeProducts
open ThetaAtomEventCylinders ThetaPeriodMeans ThetaConditionalRows
noncomputable section
local instance (T : ℕ) : NeZero T.factorial := ⟨Nat.factorial_ne_zero _⟩

theorem prime_lower {f : ℕ → ℝ} {c : ℝ} (h : ∀ᶠ p : ℕ in primes,f p ≤ c)
    (zero : Tendsto (primeMean f) atTop (𝓝 0)) : 0 ≤ c := by
  have near : Tendsto (primeMean (fun p => min (f p) c)) atTop (𝓝 0) := by
    apply primeMean_of_close (g:=f) _ zero
    intro ε he;rw [primes,eventually_inf_principal] at h
    filter_upwards [h] with p hp pr
    simpa only [min_eq_left (hp pr),sub_self,abs_zero] using he
  have C : Tendsto (primeMean (fun _ => c)) atTop (𝓝 c) := by
    apply prime_mean_of_convergence;intro ε he;simpa only [sub_self,abs_zero] using Eventually.of_forall (p:=fun p : ℕ => p.Prime → 0 < ε) (fun _ _ => he)
  exact le_of_tendsto_of_tendsto' near C (fun X => mean_mono (fun p => min_le_right (f p) c) X)

theorem original (hAP : ProgressionMangoldt) {F : G →₁[haar] ℝ} (hF : Represents residual F) :
    NullSingletonClass (haarLaw F : Measure ℝ) := by
  classical
  constructor
  intro a
  apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
  let m := (haarLaw F : Measure ℝ).real {a}
  by_contra! ne
  have hm : 0 < m := lt_of_le_of_ne measureReal_nonneg (Ne.symm ne)
  obtain ⟨P,pos⟩ := ThetaUniformAtomTests.positive hAP hF
  obtain ⟨B,hB,bd⟩ := ThetaMovingPrimeProducts.bounded hAP hF P
  obtain ⟨δ,hd,modulus⟩ := ThetaAtomDepartureTest.modulus hB (show 0 < m/8 by positivity)
  obtain ⟨T,g,period,gb,approx⟩ := ThetaAtomEventCylinders.approximate hF a (lt_min hd (show 0 < m/8 by positivity))
  let C := cylinder T g
  let A := atom F a
  let σ := ∫ x,C x ∂haar
  let b := fun n => g n-σ
  have ic : Integrable C haar := (continuous_cylinder ..).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have ia := ThetaAtomEventCylinders.integrable F a
  have S : m-σ ≤ m/8 := by
    calc _ = ∫ x,A x-C x ∂haar := by rw [integral_sub ia ic];exact congrArg (fun y => y-σ) (mass F a).symm
         _ ≤ |∫ x,A x-C x ∂haar| := le_abs_self _
         _ ≤ _ := (abs_integral_le_integral_abs ..).trans (approx.trans (min_le_right ..))
  have z : unitMean T.factorial b=0 := by
    rw [←integral_cylinder];change (∫ x,C x-σ ∂haar)=0;rw [integral_sub ic (integrable_const σ)];simp [σ]
  have Z := ThetaMovingPrimeProducts.mean_zero hAP hF (g:=b) (fun n => by simp only [b,period n]) z P
  have small := (ThetaAtomDepartureTest.original hAP hF P a).eventually_le_const (show 0 < m/8 by positivity)
  suffices 0 ≤ -(m/2) by linarith
  apply prime_lower _ Z
  filter_upwards [bd,pos,small] with p h H J
  let U := product F P p
  have mu := ThetaUniformAtomTests.product_measurable F P p
  have I : Integrable U haar := ThetaUniformAtomTests.first mu h.1
  have ma : Measurable A := measurable_const.indicator (measurableSet_eq_fun (Lp.stronglyMeasurable F).measurable measurable_const)
  have mc : Measurable C := (continuous_cylinder ..).measurable
  have av (x : G) : 0 ≤ A x ∧ A x ≤ 1 := by by_cases k : F x=a <;> simp [A,atom,Set.indicator,k]
  have cv (x : G) : 0 ≤ C x ∧ C x ≤ 1 := gb _
  have cb (x : G) : |C x-A x| ≤ 1 := by rw [abs_le];constructor <;> linarith only [(av x).1,(av x).2,(cv x).1,(cv x).2]
  have D := modulus U (fun x => C x-A x) mu (mc.sub ma) cb h.1 h.2 (by
    change (∫ x,|C x-A x| ∂haar) ≤ δ;simp_rw [abs_sub_comm (C _)];exact approx.trans (min_le_left ..))
  have ai := I.bdd_mul ma.aestronglyMeasurable (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le ((abs_of_nonneg (av x).1).le.trans (av x).2))
  have ci := I.bdd_mul mc.aestronglyMeasurable (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le ((abs_of_nonneg (cv x).1).le.trans (cv x).2))
  change (∫ x,A x*U x ∂haar) ≤ m/8 at J
  simp_rw [sub_mul] at D
  rw [integral_sub ci ai] at D
  change (∫ x,(C x-σ)*U x ∂haar) ≤ -(m/2)
  simp_rw [sub_mul];rw [integral_sub ci (I.const_mul σ),integral_const_mul]
  have σ₀ : 0 ≤ σ := by linarith
  linarith only [(abs_le.mp D).2,J,S,mul_le_mul_of_nonneg_left H σ₀,hm]

#print axioms prime_lower
#print axioms original
end
end Arxiv.«2501.03234».ThetaAtomlessHaarResidual
