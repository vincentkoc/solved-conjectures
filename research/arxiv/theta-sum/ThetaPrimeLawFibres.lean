import ThetaHaarOptimalPeriodError
import ThetaClassResidualLaws

/-! Normalized averages on the finite residue fibres of the profinite unit group. -/
namespace Arxiv.«2501.03234».ThetaPrimeLawFibres
open Finset Filter Topology Set MeasureTheory ThetaProfiniteUnits ThetaHaarUnitLevel
open ThetaConditionalHaar ThetaIdentityFiber ThetaShortConditionalLaw ThetaNaturalPrimeMeans
open ThetaConditionalRows ThetaPeriodMeans
noncomputable section

variable (q : ℕ) [NeZero q]

def cell (u : (ZMod q)ˣ) := fibre q (u:ZMod q).val

theorem mem (x : G) (u : (ZMod q)ˣ) : x∈cell q u ↔ reduction q x=u := by
  change cylinder q (selectClass (u:ZMod q).val q) x=1 ↔ _
  rw [cylinder_eq (selectClass_mod (u:ZMod q).val q)]
  simp only [selectClass,Nat.mod_eq_of_lt (ZMod.val_lt _)]
  constructor
  · intro h
    split_ifs at h with hval
    · exact Units.ext (ZMod.val_injective _ hval)
    · norm_num at h
  · rintro rfl;simp

def average (v : (ZMod q)ˣ → ℝ) := (∑ u,v u)/(q.totient:ℝ)
def localMean (H : G → ℝ) (u : (ZMod q)ˣ) := (q.totient:ℝ)*(∫ x in cell q u,H x ∂haar)

theorem mass (hAP : ProgressionMangoldt) (u : (ZMod q)ˣ) :
    haar.real (cell q u)=1/(q.totient:ℝ) :=
  ThetaConditionalHaar.mass hAP (NeZero.pos q) (ZMod.val_lt _) (ZMod.val_coe_unit_coprime _)

theorem integrate {H : G → ℝ} (hH : Integrable H haar) :
    average q (localMean q H)=∫ x,H x ∂haar := by
  classical
  have e (x : G) : ∑ u : (ZMod q)ˣ,(cell q u).indicator H x=H x := by
    simp only [Set.indicator_apply,mem];simp
  have s (u : (ZMod q)ˣ) : MeasurableSet (cell q u) := ThetaConditionalHaar.measurable ..
  simp only [average,localMean,←Finset.mul_sum]
  rw [show (∑ u : (ZMod q)ˣ,∫ x in cell q u,H x ∂haar) = ∫ x,H x ∂haar by
    simp_rw [←integral_indicator (s _)];rw [←integral_finsetSum _ (fun u _ => hH.indicator (s u))];simp_rw [e]]
  have h : (q.totient:ℝ)≠0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  field_simp

theorem law (hAP : ProgressionMangoldt) (F : G →₁[haar] ℝ) (u : (ZMod q)ˣ)
    {φ : ℝ → ℝ} (hf : Continuous φ) :
    localMean q (fun x => φ (F x)) u=∫ t,φ t ∂(ThetaShortConditionalLaw.law F
      (positive hAP (NeZero.pos q) (ZMod.val_lt _) (ZMod.val_coe_unit_coprime u))) := by
  let hc := positive hAP (NeZero.pos q) (ZMod.val_lt _) (ZMod.val_coe_unit_coprime u)
  have H := scaled_integral F hc hf
  change haar.real (cell q u)*_= _ at H
  rw [mass q hAP u] at H
  change (q.totient:ℝ)*(∫ x in fibre q (u:ZMod q).val,φ (F x) ∂haar)=∫ t,φ t ∂(ThetaShortConditionalLaw.law F hc)
  rw [←H];field_simp [Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne']

#print axioms mem
#print axioms integrate
#print axioms law
end
end Arxiv.«2501.03234».ThetaPrimeLawFibres
