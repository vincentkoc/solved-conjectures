import ThetaFixedCylinderModes
import ThetaCoprimeHaarTests

/-! Identification of an arbitrary fixed cylinder's signed covariance with the original Haar displacement. -/
namespace Arxiv.«2501.03234».ThetaHaarMixedCovariance
open Finset Filter Topology MeasureTheory Complex ThetaProfiniteUnits ThetaPrimeLaw ThetaNaturalPrimeMeans
open ThetaCharacterPrimeMeans ThetaConductorPolynomials ThetaHaarFourierPairing ThetaHaarPrimeWitness
open ThetaPeriodMeans ThetaLevelCoefficients ThetaDiagonalConstant ThetaFixedCylinderModes
open ThetaPrimeCoordinateFlip ThetaHaarPrimeDisplacement ThetaMixedPrimePairing
noncomputable section
local instance (T : ℕ) : NeZero T.factorial := ⟨Nat.factorial_ne_zero _⟩
variable {p : ℕ} [Fact p.Prime]

def productAt (F : G →₁[haar] ℝ) (P : Poly) (x : G) := ((p:ℝ)*difference F (Fact.out (p:=p.Prime)) x)*witness (p:=p) P x

private theorem pairing (hAP : ProgressionMangoldt) {F : G →₁[haar] ℝ} (hF : Represents residual F)
    {T : ℕ} {g : ℕ → ℝ} (hg : OnMod T.factorial g) (P : Poly) :
    (∫ x,((p:ℝ)^2*cylinder T g x*base (p:=p) P x)*(F x-diagonalConstant) ∂haar)=
      (moment (m:=T.factorial) g P p).re := by
  let b := ThetaPrimeFourierWitness.coefficient (p:=p) P
  let U := max T p
  let w := fun n => (p:ℝ)^2*g n*test b n
  have a := onMod_lift (Nat.factorial_dvd_factorial (le_max_left T p)) hg
  have v := onMod_lift (Nat.dvd_factorial (NeZero.pos p) le_rfl) (ThetaHaarFourierPairing.periodic b)
  have v' := onMod_lift (Nat.factorial_dvd_factorial (le_max_right T p)) v
  have hw : OnMod U.factorial w := fun n => by simp only [U,w,a n,v' n]
  have cyl (x : G) : cylinder U.factorial w x=(p:ℝ)^2*cylinder T g x*base (p:=p) P x := by
    rw [←cylinder_lift (Nat.self_le_factorial U) hw,cylinder_lift (le_max_left T p) hg,base,cylinder_lift (le_max_right T p) v];rfl
  obtain ⟨Y,H,E⟩ := ThetaHaarCylinderDifference.represents hF 1 (g:=fun _ => diagonalConstant) (fun _ => rfl)
  have J := ThetaHaarWeightedTransfer.weighted hAP H (Nat.factorial_pos U) hw
  have K := continuous_re.continuousAt.tendsto.comp (ThetaFixedCylinderModes.coefficient hAP hg (p:=p) P)
  have D : Tendsto (primeMean (fun n => w n*centered n)) atTop (𝓝 (moment (m:=T.factorial) g P p).re) := by
    apply K.congr;intro X;rw [Function.comp_apply,meanC_re]
    unfold primeMean;congr 1;apply sum_congr rfl;intro n _
    simp only [w,test,b,Complex.mul_re,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,Complex.conj_re,
      ←Complex.ofReal_natCast,←Complex.ofReal_pow,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero];ring
  rw [←tendsto_nhds_unique J D]
  apply integral_congr_ae
  filter_upwards [E] with x hx
  rw [cyl,hx];rfl

theorem original (hAP : ProgressionMangoldt) {F : G →₁[haar] ℝ} (hF : Represents residual F)
    {T : ℕ} {g : ℕ → ℝ} (hg : OnMod T.factorial g) (hp : ¬p∣T.factorial) (P : Poly) :
    (∫ x,cylinder T g x*productAt (p:=p) F P x ∂haar)=2*(moment (m:=T.factorial) g P p).re := by
  let t := flip (Fact.out (p:=p.Prime))
  let z := fun x => (p:ℝ)^2*cylinder T g x*base (p:=p) P x
  have C : Continuous z := (continuous_const.mul (continuous_cylinder T g)).mul (continuous_cylinder ..)
  obtain ⟨M,hM⟩ := isCompact_univ.exists_bound_of_continuousOn C.continuousOn
  have neg' (x : G) : z (t*x)= -z x := by
    have f := ThetaHaarUnitLevel.fixed (Fact.out (p:=p.Prime)) hp hg x
    rw [←cylinder_lift (Nat.self_le_factorial T) hg,←cylinder_lift (Nat.self_le_factorial T) hg] at f
    dsimp only [z,t];rw [f,neg,mul_neg]
  have R := ThetaHaarPrimeWitness.reflected (d:=diagonalConstant) (measurePreserving_mul_left haar t)
    (L1.integrable_coeFn F) C.aestronglyMeasurable (Eventually.of_forall fun x => hM x (Set.mem_univ _))
    neg' (integral_mul_left_eq_self (fun x => z x*(F x-diagonalConstant)) t)
  rw [←pairing hAP hF hg P]
  apply Eq.trans _ R.2
  apply integral_congr_ae;apply Eventually.of_forall;intro x
  dsimp only [z,t,productAt,witness,difference];ring

#print axioms original
end
end Arxiv.«2501.03234».ThetaHaarMixedCovariance
