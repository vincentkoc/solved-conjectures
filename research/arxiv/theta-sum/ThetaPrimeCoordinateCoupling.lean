import ThetaHaarPrimeDisplacement
import ThetaCoupledAtomBound

/-! A prime-coordinate reflection approaches the diagonal in probability and preserves the original Haar law. -/
namespace Arxiv.«2501.03234».ThetaPrimeCoordinateCoupling
open Filter Topology MeasureTheory Set ThetaProfiniteUnits ThetaPrimeLaw ThetaNaturalPrimeMeans
open ThetaCharacterPrimeMeans ThetaPrimeCoordinateFlip ThetaHaarPrimeDisplacement
open ThetaPrimeAmplitudeLimit ThetaPrimeDivisibleMass
noncomputable section

def translation (p : ℕ) : G := if h : p.Prime then flip h else 1
def moved (F : G →₁[haar] ℝ) (p : ℕ) (x : G) := F (translation p*x)

theorem marginal (F : G →₁[haar] ℝ) (p : ℕ) (s : Set ℝ) (hs : MeasurableSet s) :
    haar.real (moved F p ⁻¹' s)=(haarLaw F : Measure ℝ).real s := by
  have m := (Lp.stronglyMeasurable F).measurable
  have mp := measurePreserving_mul_left haar (translation p)
  change (haar ((fun x => translation p*x) ⁻¹' ((fun x => F x) ⁻¹' s))).toReal=_
  rw [mp.measure_preimage (m hs).nullMeasurableSet]
  change _=((Measure.map (fun x => F x) haar) s).toReal
  rw [Measure.map_apply m hs]

private theorem markov {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g) (I : Integrable (fun x => (f x-g x)^2) μ)
    {r : ℝ} (hr : 0 < r) :
    μ.real {x | r < dist (f x) (g x)} ≤ (∫ x,(f x-g x)^2 ∂μ)/r^2 := by
  let s := {x | r < dist (f x) (g x)}
  have hs : MeasurableSet s := measurableSet_lt measurable_const (hf.dist hg)
  let u := s.indicator (fun _ => (1:ℝ))
  have hi : Integrable u μ := (integrable_const _).indicator hs
  have H (x : Ω) : r^2*u x ≤ (f x-g x)^2 := by
    by_cases h : x∈s
    · rw [show u x=1 from Set.indicator_of_mem h _,mul_one]
      change r < dist (f x) (g x) at h
      rw [Real.dist_eq] at h
      simpa only [sq_abs] using pow_le_pow_left₀ hr.le h.le 2
    · simp [u,h,sq_nonneg]
  have T := integral_mono (hi.const_mul _) I H
  rw [integral_const_mul,show (∫ x,u x ∂μ)=μ.real s from integral_indicator_one hs] at T
  exact (le_div_iff₀ (sq_pos_of_pos hr)).mpr (by rwa [mul_comm])

theorem near (hAP : ProgressionMangoldt) {F : G →₁[haar] ℝ} (hF : Represents residual F)
    {r : ℝ} (hr : 0 < r) :
    Tendsto (fun p => haar.real {x | r < dist (F x) (moved F p x)}) primes (𝓝 0) := by
  have up := tendsto_natCast_atTop_atTop (R:=ℝ)
  have sq := (tendsto_pow_atTop (by decide : 2≠0)).comp up
  have den : Tendsto (fun p : ℕ => ((p:ℝ)^2)⁻¹) primes (𝓝 0) :=
    sq.inv_tendsto_atTop.mono_left inf_le_left
  have T := (ThetaPrimeDivisibleMass.original.mul den).const_mul (4/r^2)
  simp only [mul_zero] at T
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) _ T
  rw [primes,eventually_inf_principal]
  filter_upwards with p
  intro hp
  have ⟨I,B⟩ := bound hAP hF hp
  have M := markov (Lp.stronglyMeasurable F).measurable
    ((Lp.stronglyMeasurable F).measurable.comp (measurable_const_mul (flip hp))) I hr
  have h₁ : (p:ℝ)≠0 := Nat.cast_ne_zero.mpr hp.ne_zero
  simp only [moved,translation,dif_pos hp]
  apply M.trans
  calc _ ≤ (4*multipleMass p)/r^2 := div_le_div_of_nonneg_right B (sq_nonneg r)
       _ = _ := by field_simp

#print axioms marginal
#print axioms near
end
end Arxiv.«2501.03234».ThetaPrimeCoordinateCoupling
