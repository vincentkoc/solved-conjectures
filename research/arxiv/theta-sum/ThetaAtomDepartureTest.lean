import ThetaUniformAtomTests

/-! Uniformly square-integrable moving witnesses vanish on any fixed singleton event. -/
namespace Arxiv.«2501.03234».ThetaAtomDepartureTest
open Filter Topology Set MeasureTheory ThetaProfiniteUnits ThetaPrimeLaw ThetaNaturalPrimeMeans
open ThetaCharacterPrimeMeans ThetaConductorPolynomials ThetaPrimeAmplitudeLimit ThetaMovingPrimeProducts
open ThetaPrimeCoordinateCoupling ThetaUniformAtomTests ThetaAtomEventCylinders
noncomputable section

theorem modulus {B ε : ℝ} (hB : 0 < B) (he : 0 < ε) :
    ∃ δ : ℝ,0 < δ ∧ ∀ (u e : G → ℝ),Measurable u → Measurable e → (∀ x,|e x| ≤ 1) →
      Integrable (fun x => u x^2) haar → (∫ x,u x^2 ∂haar) ≤ B → (∫ x,|e x| ∂haar) ≤ δ →
      |∫ x,e x*u x ∂haar| ≤ ε := by
  let t := ε/(2*(B+1))
  have ht : 0 < t := by dsimp [t];positivity
  have h₁ : t*(B+1)=ε/2 := by dsimp [t];field_simp
  refine ⟨(ε/2)*(4*t),by positivity,?_⟩
  intro u e mu me eb I I₂ ed
  have E := ThetaUniformAtomTests.test mu me eb I ht
  have V := (div_le_iff₀ (show 0 < 4*t by positivity)).mpr ed
  linarith only [E,V,h₁,mul_le_mul_of_nonneg_left I₂ ht.le,ht]

theorem original (hAP : ProgressionMangoldt) {F : G →₁[haar] ℝ} (hF : Represents residual F)
    (P : Poly) (a : ℝ) : Tendsto (fun p => ∫ x,atom F a x*product F P p x ∂haar) primes (𝓝 0) := by
  classical
  obtain ⟨B,hB,H⟩ := ThetaMovingPrimeProducts.bounded hAP hF P
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨δ,hd,V⟩ := modulus hB (half_pos he)
  rw [primes,eventually_inf_principal] at H ⊢
  filter_upwards [H,show ∀ᶠ p : ℕ in atTop,p.Prime → haar.real (ThetaCoupledAtomBound.moved (fun x => F x) (moved F p) a) < δ by
    have T := (ThetaCoupledAtomBound.single (marginal F) (fun _ hr => near hAP hF hr) a).eventually_lt_const hd
    simpa only [primes,eventually_inf_principal,Set.mem_setOf_eq] using T] with p h d hp
  let U := product F P p
  let s := ThetaCoupledAtomBound.moved (fun x => F x) (moved F p) a
  let e := s.indicator (fun _ => (1:ℝ))
  have mf := (Lp.stronglyMeasurable F).measurable
  have hs : MeasurableSet s := (measurableSet_eq_fun mf measurable_const).inter
    (measurableSet_eq_fun mf (mf.comp (measurable_const_mul (translation p)))).compl
  have K (x : G) : atom F a x*U x=e x*U x := by
    by_cases ha : F x=a
    · by_cases v : F x=moved F p x
      · have z : U x=0 := by
          simp only [moved,translation,dif_pos hp] at v
          simp only [U,product,dif_pos hp,ThetaHaarMixedCovariance.productAt,ThetaHaarPrimeDisplacement.difference]
          change ((p:ℝ)*(F x-F (ThetaPrimeCoordinateFlip.flip hp*x)))*_ = 0
          rw [sub_eq_zero.mpr v,mul_zero,zero_mul]
        rw [z,mul_zero,mul_zero]
      · rw [show e x=1 from Set.indicator_of_mem (show x∈s from ⟨ha,v⟩) _,show atom F a x=1 from Set.indicator_of_mem (show x∈{y : G | F y=a} from ha) _]
    · rw [show atom F a x=0 from Set.indicator_of_notMem (show x∉{y : G | F y=a} from ha) _,show e x=0 from Set.indicator_of_notMem (show x∉s from fun h => ha h.1) _]
  have B₁ (x : G) : |e x|=e x ∧ |e x| ≤ 1 := by by_cases h : x∈s <;> simp [e,h]
  have R := V U e (product_measurable ..) (measurable_const.indicator hs) (fun x => (B₁ x).2)
    (h hp).1 (h hp).2 (by simp_rw [fun x => (B₁ x).1];exact (show (∫ x,e x ∂haar)=haar.real s from integral_indicator_one hs).trans_le (d hp).le)
  rw [Real.dist_eq,sub_zero];change |∫ x,atom F a x*U x ∂haar| < ε;simp_rw [K];exact R.trans_lt (half_lt_self he)

#print axioms modulus
#print axioms original
end
end Arxiv.«2501.03234».ThetaAtomDepartureTest
