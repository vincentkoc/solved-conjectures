import ThetaPrimeClassPredictors
import ThetaClassTestVariance
import ThetaPrimeFreeConductorLimit

/-! Nonlinear residue-class biases are bounded by the variance at conductors divisible by the prime modulus. -/
namespace Arxiv.«2501.03234».ThetaNonlinearClassVariance
open Filter Topology Set MeasureTheory ThetaProfiniteUnits ThetaPrimeLaw ThetaNaturalPrimeMeans
open ThetaCharacterPrimeMeans ThetaPeriodMeans ThetaHaarOptimalPeriodError ThetaPrimeLawFibres
open ThetaPrimeDivisibleMass ThetaPrimeFreeConductorLimit ThetaDisjointPrimeCofactors
noncomputable section

def bias (q : ℕ) [NeZero q] (F : G →₁[haar] ℝ) (φ : ℝ → ℝ) (u : (ZMod q)ˣ) :=
  localMean q (fun x => φ (F x)) u-(∫ x,φ (F x) ∂haar)

def spread (q : ℕ) [NeZero q] (F : G →₁[haar] ℝ) (φ : ℝ → ℝ) :=
  ThetaPrimeLawFibres.average q (fun u => (bias q F φ u)^2)

theorem cost (hAP : ProgressionMangoldt) {F : G →₁[haar] ℝ} (hF : Represents residual F)
    {q m : ℕ} [NeZero q] [NeZero m] (hc : m.Coprime q) {g : ℕ → ℝ} (hg : OnMod m g)
    (I : Integrable (fun x => (F x-cylinder m g x)^2) haar) {φ : ℝ → ℝ} (hp : LipschitzWith 1 φ) :
    spread q F φ ≤ ∫ x,(F x-cylinder m g x)^2 ∂haar := by
  let H := fun x : G => φ (F x)
  let C := fun x : G => φ (cylinder m g x)
  let e := fun x : G => H x-C x
  obtain ⟨Y,_,hy⟩ := ThetaConditionalHaar.composed hF hp
  have ih : Integrable H haar := (integrable_congr hy).mp (L1.integrable_coeFn Y)
  have ic : Integrable C haar := (hp.continuous.comp (continuous_cylinder m g)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have i : Integrable e haar := ih.sub ic
  have he (x : G) : e x^2 ≤ (F x-cylinder m g x)^2 := by
    have r := hp.dist_le_mul (F x) (cylinder m g x)
    simp only [Real.dist_eq,NNReal.coe_one,one_mul] at r
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) r 2
  have j : Integrable (fun x => e x^2) haar := I.mono' (i.aestronglyMeasurable.pow 2)
    (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le ((abs_of_nonneg (sq_nonneg _)).le.trans (he x)))
  have sub (u : (ZMod q)ˣ) : localMean q e u=localMean q H u-(∫ x,C x ∂haar) := by
    rw [←ThetaPrimeClassPredictors.flat hAP hc hg φ u];unfold localMean;change _*(∫ x in cell q u,H x-C x ∂haar)=_
    rw [integral_sub ih.integrableOn ic.integrableOn,mul_sub]
  have h := ThetaClassTestVariance.center q (localMean q H) (∫ x,C x ∂haar)
  rw [integrate q ih] at h
  change ThetaPrimeLawFibres.average q (fun u => (localMean q H u-∫ x,H x ∂haar)^2) ≤ _
  apply h.trans
  simp_rw [←sub]
  exact (ThetaClassTestVariance.project q hAP i j).trans (integral_mono j I he)

theorem original (hAP : ProgressionMangoldt) {F : G →₁[haar] ℝ} (hF : Represents residual F)
    {q : ℕ} (hq : q.Prime) [NeZero q] {φ : ℝ → ℝ} (hp : LipschitzWith 1 φ) :
    spread q F φ ≤ multipleMass q := by
  apply ge_of_tendsto (ThetaPrimeFreeConductorLimit.limit hq)
  apply Eventually.of_forall;intro N
  let m := level q N
  have hm : 0 < m := ThetaPrimeFreeConductorLimit.positive q N
  let inst : NeZero m := ⟨hm.ne'⟩
  obtain ⟨g,hg,I,B⟩ := period hAP hF m hm
  have hc : m.Coprime q := (hq.coprime_iff_not_dvd.mpr (free hq N)).symm
  exact (cost hAP hF hc hg I hp).trans B

#print axioms cost
#print axioms original
end
end Arxiv.«2501.03234».ThetaNonlinearClassVariance
