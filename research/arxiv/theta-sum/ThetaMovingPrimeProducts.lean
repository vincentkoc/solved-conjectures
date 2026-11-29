import ThetaHaarMixedCovariance
import ThetaPrimeCoordinateCoupling
import ThetaDiffuseMassInequality

/-! Zero-mean fixed cylinders cancel in the moving-prime average of the true signed Haar witness. -/
namespace Arxiv.«2501.03234».ThetaMovingPrimeProducts
open Finset Filter Topology MeasureTheory Complex ThetaProfiniteUnits ThetaPrimeLaw ThetaNaturalPrimeMeans
open ThetaCharacterPrimeMeans ThetaHaarMixedCovariance ThetaHaarPrimeWitness ThetaHaarPrimeDisplacement
open ThetaConductorPolynomials ThetaCoprimeCharacterTensor ThetaLevelCoefficients ThetaPeriodMeans
open ThetaConditionalRows ThetaPrimeAmplitudeLimit ThetaPrimeDivisibleMass ThetaDiffuseMassInequality
noncomputable section
local instance (T : ℕ) : NeZero T.factorial := ⟨Nat.factorial_ne_zero _⟩

def product (F : G →₁[haar] ℝ) (P : Poly) (p : ℕ) (x : G) := if h : p.Prime then
  let _ : Fact p.Prime := ⟨h⟩
  productAt (p:=p) F P x
  else 0

theorem mean_zero (hAP : ProgressionMangoldt) {F : G →₁[haar] ℝ} (hF : Represents residual F)
    {T : ℕ} {g : ℕ → ℝ} (hg : OnMod T.factorial g) (zero : unitMean T.factorial g=0) (P : Poly) :
    Tendsto (primeMean (fun p => ∫ x,cylinder T g x*product F P p x ∂haar)) atTop (𝓝 0) := by
  have H := continuous_re.continuousAt.tendsto.comp (ThetaFixedCylinderModes.cancels hAP zero P)
  simp only [Function.comp_def,meanC_re,zero_re] at H
  have K := H.const_mul 2
  rw [mul_zero] at K
  apply primeMean_of_close (g:=fun p => 2*(ThetaFixedCylinderModes.moment (m:=T.factorial) g P p).re) _ ?_
  · intro ε he;filter_upwards [eventually_gt_atTop T.factorial] with p hp pr
    let : Fact p.Prime := ⟨pr⟩
    have nd : ¬p∣T.factorial := fun hd => hp.not_ge (Nat.le_of_dvd (Nat.factorial_pos _) hd)
    simp only [product,dif_pos pr,ThetaHaarMixedCovariance.original hAP hF hg nd,sub_self,abs_zero];exact he
  · apply K.congr;intro X;simp only [primeMean,←mul_div_assoc,mul_sum]

theorem bounded (hAP : ProgressionMangoldt) {F : G →₁[haar] ℝ} (hF : Represents residual F) (P : Poly) :
    ∃ B : ℝ,0 < B ∧ ∀ᶠ p : ℕ in primes,Integrable (fun x => product F P p x^2) haar ∧
      (∫ x,product F P p x^2 ∂haar) ≤ B := by
  let M := cap P
  let B := 4*(constantSum+1)*M^2
  have hm : 0 < M := cap_pos _
  have hB : 0 < B := by dsimp [B];have := ThetaPrimeDivisibleMass.positive;positivity
  refine ⟨B,hB,?_⟩
  have H := ThetaPrimeDivisibleMass.original.eventually_le_const (show constantSum < constantSum+1 by linarith)
  rw [primes,eventually_inf_principal] at H ⊢
  filter_upwards [H,eventually_gt_atTop 2] with p h hp
  intro pr
  let : Fact p.Prime := ⟨pr⟩
  have ⟨I,E⟩ := ThetaHaarPrimeDisplacement.bound hAP hF pr
  let W := fun x => (p:ℝ)*difference F pr x
  let Z := witness (p:=p) P
  have M₂ (x : G) : ‖Z x^2‖ ≤ M^2 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    have u := (ThetaHaarPrimeWitness.bound P (pr.odd_of_ne_two hp.ne') x).trans (show _ ≤ M by dsimp [M,cap];linarith)
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) u 2
  have A : Integrable (fun x => W x^2) haar := by simp only [W,mul_pow];exact I.const_mul _
  have mz : Continuous Z := continuous_const.mul (continuous_cylinder ..)
  have J := A.mul_bdd (mz.pow 2).aestronglyMeasurable (Eventually.of_forall M₂)
  have eq (x : G) : product F P p x^2=W x^2*Z x^2 := by simp only [product,dif_pos pr,productAt,W,Z,mul_pow]
  simp_rw [eq]
  refine ⟨J,(integral_mono J (A.mul_const (M^2)) (fun x => mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.trans_le (M₂ x))) (sq_nonneg _))).trans ?_⟩
  rw [integral_mul_const]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simp only [W,mul_pow];rw [integral_const_mul]
  linarith only [mul_le_mul_of_nonneg_left E (sq_nonneg (p:ℝ)),h pr]

#print axioms mean_zero
#print axioms bounded
end
end Arxiv.«2501.03234».ThetaMovingPrimeProducts
