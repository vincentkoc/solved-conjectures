import ThetaHardyExpandedOrbit
import ThetaHardyHaarFrequency

/-! The interaction estimate transfers to probability measures invariant under the chosen shifts. -/
noncomputable section
open MeasureTheory Real Filter Finset
namespace Arxiv.«2501.03234».ThetaHardyInvariantFrequency
open ThetaProfiniteUnits ThetaHardyPowerFunction ThetaHardyPrimeDamping ThetaHardyPrimeLinearization
open ThetaHardyOrbitProduct ThetaHardyIndependentShifts ThetaHardyDivisorMass ThetaHardyFlipTerms
open ThetaHardyRowExpansionLimit ThetaHardyHaarFrequency

lemma integrate (μ : Measure G) (l : List Prime) (f : List Choice → G → ℂ) (hi : ∀ s,Integrable (f s) μ) :
    Integrable (fun x => draw l (fun s => f s x)) μ ∧
    (∫ x,draw l (fun s => f s x) ∂μ)=draw l (fun s => ∫ x,f s x ∂μ) := by
  induction l generalizing f with
  | nil => exact ⟨hi [],rfl⟩
  | cons p l ih =>
    let : Fact p.1.Prime := ⟨p.2⟩
    let F (v : (ZMod p.1)ˣ) (x : G) := draw l (fun s => f (⟨p.1,p.2,v⟩::s) x)
    have I (v : (ZMod p.1)ˣ) := ih (fun s => f (⟨p.1,p.2,v⟩::s)) (fun s => hi _)
    have integrableF (v : (ZMod p.1)ˣ) : Integrable (F v) μ := (I v).1
    constructor
    · change Integrable (fun x : G => ((p.1:ℝ)-1)⁻¹ • (∑ v,F v x)) μ
      exact (integrable_finsetSum (f:=F) univ (fun v _ => integrableF v)).smul (((p.1:ℝ)-1)⁻¹)
    · change (∫ x,((p.1:ℝ)-1)⁻¹ • (∑ v,F v x) ∂μ)=_
      rw [integral_smul,integral_finsetSum (f:=F) _ (fun v _ => integrableF v)]
      simp only [F,(fun v => (I v).2)]
      rfl


def transform (μ : Measure G) (d t : ℝ) := ∫ x,wave (t*mark d x) ∂μ

theorem bound (μ : Measure G) [IsProbabilityMeasure μ] {d t ρ σ : ℝ}
    (hd : 0<d) (ht : 0≤t) (hr : 0<ρ) (one : ρ≤1) (hs : 0≤σ)
    (l : List Prime) (nd : (l.map Subtype.val).Nodup) (sc : ∀ p∈l,scale p.1 d≤σ)
    (small : (l.length:ℝ)*(2*ρ⁻¹*σ)≤1/2)
    (fix : ∀ s : List Choice,s.map Choice.prime=l.map Subtype.val →
      MeasurePreserving (fun x : G => joint s*x) μ μ)
    (damp : ∀ x p,p∈l → ‖single (fun c => wave (t*displacement d x c)) p‖≤ρ) :
    ‖transform μ d t‖≤ρ^l.length*exp ((2*t)*(2*((l.length:ℝ)*(2*ρ⁻¹*σ))^2)*(∑' z,mass d z)) := by
  let f (x : G) := wave (t*mark d x)
  have cont : Continuous f := by
    have C := continuous_mark hd
    dsimp only [f,wave];fun_prop
  have cs (s : List Choice) : Continuous (direct d t · s) :=
    cont.comp (continuous_const.mul continuous_id)
  have hi (s : List Choice) : Integrable (direct d t · s) μ :=
    (cs s).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have I := (ThetaHardyInvariantFrequency.integrate μ l (fun s x => direct d t x s) hi).2
  have id := draw_eq l (fun s => ∫ x,direct d t x s ∂μ) (fun _ => transform μ d t) (by
    intro s valid
    change (∫ x,f (joint s*x) ∂μ)=∫ x,f x ∂μ
    rw [←integral_map (fix s valid).measurable.aemeasurable cont.aestronglyMeasurable,(fix s valid).map_eq])
  rw [id,const_draw] at I
  rw [←I]
  exact (norm_integral_le_of_norm_le (integrable_const _) (Eventually.of_forall (fun x =>
    ThetaHardyExpandedOrbit.bound hd ht hr one hs l nd sc small x (damp x)))).trans_eq (by simp)

#print axioms bound
end Arxiv.«2501.03234».ThetaHardyInvariantFrequency
