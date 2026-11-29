import ThetaHardyFamilyFourth
import ThetaHardyPrimeCubicTransfer

/-! The prime mean of the worst beta-normalized error across a finite family has a bounded cubic limit, independently of the family size. -/
noncomputable section
open Finset Filter Topology MeasureTheory Real
namespace Arxiv.«2501.03234».ThetaHardyFamilyRisk
open ThetaHardyFamilyLaw ThetaHardyBinomialSamples ThetaHardyEndpointDenominators ThetaHardyEndpointPowerSaving
open ThetaHardyBetaMass ThetaHardyBinomialResidual ThetaProfiniteUnits ThetaNaturalPrimeMeans

def weight (b : ℝ) (k : ℕ) (d : ℝ) := 2^b*mass k (b/d)
lemma weight_pos {b d : ℝ} (hb : 0<b) (hd : 0<d) (k : ℕ) : 0<weight b k d := by
  unfold weight mass
  have a := div_pos hb hd
  exact mul_pos (rpow_pos_of_pos (by norm_num) _) (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
    (prod_pos (fun i _ => by positivity)))

theorem moments {b : ℝ} (hb : 0<b) (h : 3*b<2*saving) (hAP : ProgressionMangoldt) :
    ∃ C : ℝ,0<C ∧ ∀ (n : ℕ) (K : Fin n → ℕ) (d : Fin n → ℝ), (∀ i,0<K i) → (∀ i,0<d i) →
      let Z := maximum K d (fun i => weight b (K i) (d i))
      ∃ v : ℝ,0≤v ∧ v≤C ∧ Tendsto (primeMean (fun p => Z p^3)) atTop (𝓝 v) := by
  obtain ⟨A,nn,hi,H⟩ := ThetaHardyMaximalPrimeRecovery.pointwise hb h
  let B := ∫ x,A x^3 ∂haar
  have bp : 0≤B := integral_nonneg (fun x => pow_nonneg (nn x) _)
  refine ⟨B+1,by linarith,?_⟩
  intro n K d hk hd
  let w (i : Fin n) := weight b (K i) (d i)
  let Y := profile K d w
  have wp i := weight_pos hb (hd i) (K i)
  have yn x : 0≤Y x := norm_nonneg _
  have H3 : ∀ᵐ x ∂haar,|Y x|^3≤A x^3 := by
    filter_upwards [H] with x hx
    rw [abs_of_nonneg (yn x)]
    apply pow_le_pow_left₀ (yn x) _ 3
    apply (pi_norm_le_iff_of_nonneg (nn x)).mpr
    intro i
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (wp i),div_le_iff₀ (wp i),abs_sub_comm]
    exact hx.2.1 _ (hk i) _ (hd i)
  have hm := measurable_profile K hd w
  have J : Integrable (fun x => |Y x|^3) haar := hi.mono' (hm.abs.pow_const 3).aestronglyMeasurable
    (H3.mono (fun x hx => by simpa only [Real.norm_of_nonneg (pow_nonneg (abs_nonneg (Y x)) 3)] using hx))
  obtain ⟨ν,W,eq⟩ := weak hAP K hd w
  obtain ⟨B4,_,H4⟩ := ThetaHardyFamilyFourth.fourth hAP K hd w
  refine ⟨∫ x,|Y x|^3 ∂haar,integral_nonneg (fun _ => by positivity),
    (integral_mono_ae J hi H3).trans (le_add_of_nonneg_right zero_le_one : B≤B+1),?_⟩
  have L := ThetaHardyPrimeCubicTransfer.moment hm J eq W H4
  simpa only [maximum,abs_of_nonneg (norm_nonneg _)] using L

#print axioms moments
end Arxiv.«2501.03234».ThetaHardyFamilyRisk
