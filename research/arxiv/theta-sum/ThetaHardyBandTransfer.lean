import ThetaHardyBandUniformity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! A reciprocal tail profile determines the absolute mass in each fixed positive band. -/
noncomputable section
open Finset Real Filter Topology
namespace Arxiv.«2501.03234».ThetaHardyBandTransfer
open ThetaHardyBandLayers

theorem original {ι α : Type*} {l : Filter ι} (A : ι → Finset α) (f : ι → α → ℝ)
    (D : ι → ℝ) {c : ℝ} (dp : ∀ᶠ i in l,0≤D i)
    (profile : ∀ x : ℝ,0<x → Tendsto (fun i => tally (A i) (f i) x/D i) l (𝓝 (c/x)))
    {a b : ℝ} (ha : 0<a) (ab : a≤b) :
    Tendsto (fun i => weight (A i) (f i) a b/D i) l (𝓝 (c*log (b/a))) := by
  have hb := ha.trans_le ab
  let F i x := tally (A i) (f i) x/D i
  have anti : ∀ᶠ i in l,Antitone (F i) := by
    filter_upwards [dp] with i d
    intro x y xy
    exact div_le_div_of_nonneg_right (sum_le_sum fun h _ => step_anti (f i h) xy) d
  have v := ThetaHardyBandUniformity.integral anti
    (g:=fun x => c/x) (fun x hx => continuousAt_const.div continuousAt_id hx.ne') profile ha ab
  have eq : (∫ x in a..b,c/x)=c*log (b/a) := by
    simp only [div_eq_mul_inv c,intervalIntegral.integral_const_mul,integral_inv_of_pos ha hb]
  rw [eq] at v
  have L := (((profile a ha).const_mul a).sub ((profile b hb).const_mul b)).add v
  have cancel : a*(c/a)-b*(c/b)=0 := by field_simp <;> ring
  rw [cancel,zero_add] at L
  apply L.congr
  intro i
  change a*(tally (A i) (f i) a/D i)-b*(tally (A i) (f i) b/D i)+(∫ x in a..b,tally (A i) (f i) x/D i)=_
  rw [intervalIntegral.integral_div,identity _ _ ab]
  ring

end Arxiv.«2501.03234».ThetaHardyBandTransfer
#print axioms Arxiv.«2501.03234».ThetaHardyBandTransfer.original
