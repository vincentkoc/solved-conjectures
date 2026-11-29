import ThetaPrimeClassPredictors

/-! The exact law of any predictor of period coprime to the prime modulus
is unchanged on every reduced fibre. Quadratic costs localize by the fibre mass. -/
namespace Arxiv.«2501.03234».ThetaClassProxyLaw
open Topology Set MeasureTheory ProbabilityTheory ThetaNaturalPrimeMeans ThetaPrimeLawFibres ThetaProfiniteUnits
open ThetaPeriodMeans
noncomputable section
variable (q : ℕ) [NeZero q]

def source (u : (ZMod q)ˣ) := cond haar (cell q u)

theorem nonzero (hAP : ProgressionMangoldt) (u : (ZMod q)ˣ) : haar (cell q u)≠0 :=
  ThetaShortConditionalLaw.positive hAP (NeZero.pos q) (ZMod.val_lt _) (ZMod.val_coe_unit_coprime _)

theorem prob (hAP : ProgressionMangoldt) (u : (ZMod q)ˣ) : IsProbabilityMeasure (source q u) :=
  cond_isProbabilityMeasure (nonzero q hAP u)

theorem integral (hAP : ProgressionMangoldt) (u : (ZMod q)ˣ) (H : G → ℝ) :
    (∫ x,H x ∂(source q u))=localMean q H u := by
  simp only [source,ProbabilityTheory.cond,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,localMean]
  rw [←measureReal_def,ThetaPrimeLawFibres.mass q hAP u,one_div,inv_inv]

theorem integrable (hAP : ProgressionMangoldt) (u : (ZMod q)ˣ) {H : G → ℝ} (I : Integrable H haar) :
    Integrable H (source q u) := I.integrableOn.smul_measure (ENNReal.inv_ne_top.mpr (nonzero q hAP u))

theorem cost (hAP : ProgressionMangoldt) (u : (ZMod q)ˣ) {H : G → ℝ} (I : Integrable H haar)
    (hn : ∀ x,0 ≤ H x) : (∫ x,H x ∂(source q u)) ≤ (q.totient:ℝ)*(∫ x,H x ∂haar) := by
  rw [integral q hAP u];unfold localMean
  exact mul_le_mul_of_nonneg_left (setIntegral_le_integral I (Filter.Eventually.of_forall hn)) (Nat.cast_nonneg _)

theorem identical (hAP : ProgressionMangoldt) {m : ℕ} [NeZero m] (hc : m.Coprime q)
    {g : ℕ → ℝ} (hg : OnMod m g) (u : (ZMod q)ˣ) :
    (source q u).map (cylinder m g)=haar.map (cylinder m g) := by
  classical
  let inst := prob q hAP u
  have mc := (continuous_cylinder m g).measurable
  ext s hs
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change ((source q u).map (cylinder m g)).real s=(haar.map (cylinder m g)).real s
  simp_rw [map_measureReal_apply mc hs,←integral_indicator_one (mc hs)]
  let φ := s.indicator (fun _ => (1:ℝ))
  have e (x : G) : ((cylinder m g) ⁻¹' s).indicator (fun _ => (1:ℝ)) x=φ (cylinder m g x) := by
    by_cases k : cylinder m g x∈s <;> simp [φ,k]
  change (∫ x,((cylinder m g) ⁻¹' s).indicator (fun _ => (1:ℝ)) x ∂source q u)=∫ x,((cylinder m g) ⁻¹' s).indicator (fun _ => (1:ℝ)) x ∂haar
  simp_rw [e]
  rw [integral q hAP u,ThetaPrimeClassPredictors.flat hAP hc hg]

#print axioms integral
#print axioms cost
#print axioms identical
end
end Arxiv.«2501.03234».ThetaClassProxyLaw
