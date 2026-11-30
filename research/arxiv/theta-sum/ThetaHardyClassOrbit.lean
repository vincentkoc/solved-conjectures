import ThetaHardyInvariantFrequency
import ThetaHardyLawFourierSamples
import ThetaShortConditionalLaw

/-! A fixed residue restriction preserves every translation at prime coordinates above its modulus. -/
noncomputable section
open MeasureTheory Filter Real ProbabilityTheory Set
namespace Arxiv.«2501.03234».ThetaHardyClassOrbit
open ThetaProfiniteUnits ThetaHardyPrimeLinearization ThetaHardyPrimeTranslations ThetaHardyTranslatedRows
open ThetaHaarUnitLevel ThetaConditionalHaar ThetaShortClassMeans ThetaIdentityFiber
open ThetaHardyPrimeDamping ThetaHardyPowerFunction ThetaHardyPowerPrimeLaw ThetaHardyInvariantFrequency
open ThetaHardyLawFourierSamples

theorem preserving {q : ℕ} (hq : 0<q) (r : ℕ) (s : List Choice) (hs : ∀ v∈s,q<v.prime) :
    MeasurePreserving (fun x : G => joint s*x) (cond haar (fibre q r)) (cond haar (fibre q r)) := by
  let : NeZero q := ⟨hq.ne'⟩
  have e : reduction q (joint s)=1 := by
    induction s with
    | nil => simp [joint]
    | cons c s ih =>
      have a := away c.hp (val_coprime c.hp c.unit) (show ¬c.prime∣q from
        fun h => (hs c (by simp)).not_ge (Nat.le_of_dvd hq h))
      have t := ih (fun j hj => hs j (List.mem_cons_of_mem c hj))
      simpa only [joint,List.map_cons,List.prod_cons,map_mul,show reduction q (translation c)=1 from a,one_mul] using t
  have pre : (fun x : G => joint s*x) ⁻¹' fibre q r=fibre q r := by
    ext x
    change (cylinder q (selectClass r q) (joint s*x)=1) ↔ cylinder q (selectClass r q) x=1
    rw [cylinder_eq (selectClass_mod r q),cylinder_eq (selectClass_mod r q),map_mul,e,one_mul]
  have H := (measurePreserving_mul_left haar (joint s)).restrict_preimage (ThetaConditionalHaar.measurable q r)
  rw [pre] at H
  exact H.smul_measure _

theorem characteristic {d : ℝ} (hd : 0<d) {q r : ℕ} (hc : haar (fibre q r)≠0) (t : ℝ) :
    charFun (ThetaShortConditionalLaw.law (markL1 hd) hc).toMeasure t=transform (cond haar (fibre q r)) d t := by
  rw [charFun_apply_real]
  let μ := cond haar (fibre q r)
  have ae := (Lp.aestronglyMeasurable (markL1 hd)).aemeasurable.mono_ac (cond_absolutelyContinuous (μ:=haar) (s:=fibre q r))
  change (∫ x,Complex.exp ((t:ℂ)*x*Complex.I) ∂(μ.map (fun x => markL1 hd x)))=_
  rw [integral_map ae (f:=fun x : ℝ => Complex.exp ((t:ℂ)*x*Complex.I)) (by fun_prop)]
  apply integral_congr_ae
  have rep : (fun x => markL1 hd x)=ᵐ[μ]mark d :=
    cond_absolutelyContinuous.ae_eq ((markIntegrable hd).coeFn_toL1)
  filter_upwards [rep] with x hx
  simp only [Function.comp_apply,hx,wave,Complex.ofReal_mul]

#print axioms preserving
#print axioms characteristic
end Arxiv.«2501.03234».ThetaHardyClassOrbit
