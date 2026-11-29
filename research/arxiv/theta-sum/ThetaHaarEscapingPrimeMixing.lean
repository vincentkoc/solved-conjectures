import ThetaHaarAtomMarkers
import ThetaPrimeAmplitudeLimit

/-! Bounded functions of an escaping prime coordinate decorrelate from each fixed finite residual-value event. -/
namespace Arxiv.«2501.03234».ThetaHaarEscapingPrimeMixing
open Filter Topology Set MeasureTheory ThetaProfiniteUnits ThetaPrimeLaw ThetaPeriodMeans
open ThetaHaarAtomMarkers ThetaPrimeAmplitudeLimit
noncomputable section

private theorem error_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {u a z : Ω → ℝ} {M : ℝ} (hu : Integrable u μ) (ha : Integrable a μ) (hz : Integrable z μ)
    (hM : ∀ x,|z x| ≤ M) (prod : (∫ x,a x*z x ∂μ)=(∫ x,a x ∂μ)*(∫ x,z x ∂μ)) :
    |(∫ x,u x*z x ∂μ)-(∫ x,u x ∂μ)*(∫ x,z x ∂μ)| ≤ (2*M)*(∫ x,|u x-a x| ∂μ) := by
  have bd : ∀ᵐ x ∂μ,‖z x‖ ≤ M := Eventually.of_forall (fun x => (Real.norm_eq_abs _).trans_le (hM x))
  have J := hu.sub ha
  have Z := (abs_integral_le_integral_abs (f:=z) (μ:=μ)).trans (integral_mono hz.abs (integrable_const M) hM)
  rw [integral_const,probReal_univ,one_smul] at Z
  have L : |∫ x,(u x-a x)*z x ∂μ| ≤ (∫ x,|u x-a x| ∂μ)*M := by
    apply (abs_integral_le_integral_abs ..).trans
    rw [←integral_mul_const]
    apply integral_mono (J.mul_bdd hz.aestronglyMeasurable bd).abs (J.abs.mul_const M)
    intro x;change |(u x-a x)*z x| ≤ |u x-a x| * M;rw [abs_mul];exact mul_le_mul_of_nonneg_left (hM x) (abs_nonneg _)
  have R := mul_le_mul (abs_integral_le_integral_abs (f:=fun x => u x-a x) (μ:=μ)) Z (abs_nonneg _) (integral_nonneg fun _ => abs_nonneg _)
  rw [←abs_mul] at R
  have E : (∫ x,u x*z x ∂μ)-(∫ x,u x ∂μ)*(∫ x,z x ∂μ)=
      (∫ x,(u x-a x)*z x ∂μ)-(∫ x,u x-a x ∂μ)*(∫ x,z x ∂μ) := by
    simp_rw [sub_mul];rw [integral_sub (hu.mul_bdd hz.aestronglyMeasurable bd) (ha.mul_bdd hz.aestronglyMeasurable bd),integral_sub hu ha,prod];ring
  rw [E]
  calc _ ≤ _ := abs_sub _ _
       _ ≤ _ := add_le_add L R
       _ = _ := by ring

theorem mix {f : ℕ → ℝ} {F : G →₁[haar] ℝ} (hF : Represents f F) (s : Finset ℝ)
    {M ε : ℝ} (hM : 0 < M) (he : 0 < ε) :
    ∀ᶠ p : ℕ in primes,∀ b : ℕ → ℝ,OnMod p b → (∀ x,|cylinder p b x| ≤ M) →
    |(∫ x,marker F s x*cylinder p b x ∂haar)-(∫ x,marker F s x ∂haar)*(∫ x,cylinder p b x ∂haar)| ≤ ε := by
  obtain ⟨T,g,hg,h⟩ := approximate hF s (div_pos he (show 0 < 2*M by positivity))
  rw [primes,eventually_inf_principal]
  filter_upwards [eventually_gt_atTop T.factorial] with p hp
  intro prime b hb B
  let : NeZero p := ⟨prime.ne_zero⟩
  have hc := (prime.coprime_iff_not_dvd.mpr (fun hd => hp.not_ge (Nat.le_of_dvd (Nat.factorial_pos _) hd))).symm
  have Im : Integrable (marker F s) haar := (integrable_const (1:ℝ)).indicator (((Lp.stronglyMeasurable F).measurable s.measurableSet).compl)
  have Ic (m : ℕ) (a : ℕ → ℝ) : Integrable (cylinder m a) haar := (continuous_cylinder m a).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have Z := error_bound Im (Ic T g) (Ic p b) B (ThetaCoprimeHaarTests.product hc hg hb)
  exact Z.trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity)))

#print axioms mix
end
end Arxiv.«2501.03234».ThetaHaarEscapingPrimeMixing
