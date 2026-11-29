import ThetaHaarOptimalPeriodError
import ThetaPrimeFreeConductorLimit

/-! The Haar mean square of a single prime-coordinate sign change is controlled by exactly the conductor mass divisible by that prime. -/
namespace Arxiv.«2501.03234».ThetaHaarPrimeDisplacement
open ThetaNaturalPrimeMeans Filter Topology MeasureTheory ThetaProfiniteUnits ThetaPrimeLaw ThetaCharacterPrimeMeans
open ThetaPrimeCoordinateFlip ThetaPrimeFreeConductorLimit ThetaDisjointPrimeCofactors ThetaPrimeDivisibleMass
noncomputable section

def difference (F : G →₁[haar] ℝ) {p : ℕ} (hp : p.Prime) (x : G) : ℝ := F x-F (flip hp*x)

private theorem quadratic {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (f c : Ω → ℝ) {t : Ω → Ω} (mp : MeasurePreserving t μ μ) (hf : Measurable f)
    (fixed : ∀ x,c (t x)=c x) (I : Integrable (fun x => (f x-c x)^2) μ)
    (same : (∫ x,(f (t x)-c (t x))^2 ∂μ)=∫ x,(f x-c x)^2 ∂μ) :
    Integrable (fun x => (f x-f (t x))^2) μ ∧
    (∫ x,(f x-f (t x))^2 ∂μ) ≤ 4*(∫ x,(f x-c x)^2 ∂μ) := by
  let U := fun x => (f x-c x)^2
  change Integrable U μ at I
  have J : Integrable (U ∘ t) μ := mp.integrable_comp_of_integrable I
  have M := (I.const_mul 2).add (J.const_mul 2)
  have H (x : Ω) : (f x-f (t x))^2 ≤ 2*U x+2*U (t x) := by
    simp only [U,fixed];nlinarith only [sq_nonneg (f x+f (t x)-2*c x)]
  have meas := (hf.sub (hf.comp mp.measurable)).pow_const 2
  have W := M.mono' meas.aestronglyMeasurable (Eventually.of_forall (fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)];exact H x))
  refine ⟨W,(integral_mono W M H).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (I.const_mul 2) (J.const_mul 2),integral_const_mul,integral_const_mul]
  change 2*(∫ x,U x ∂μ)+2*(∫ x,U (t x) ∂μ) ≤ 4*(∫ x,U x ∂μ)
  change (∫ x,U (t x) ∂μ)=(∫ x,U x ∂μ) at same
  rw [same];linarith

private theorem finite_bound (hAP : ProgressionMangoldt) {F : G →₁[haar] ℝ} (hF : Represents residual F)
    {p : ℕ} (hp : p.Prime) {m : ℕ} (hm : 0 < m) (hd : ¬p∣m) :
    Integrable (fun x => (difference F hp x)^2) haar ∧
    (∫ x,(difference F hp x)^2 ∂haar) ≤ 4*missing m := by
  let : NeZero m := ⟨hm.ne'⟩
  obtain ⟨g,hg,I,B⟩ := ThetaHaarOptimalPeriodError.period hAP hF m hm
  have Q := quadratic (fun x => F x) (cylinder m g) (measurePreserving_mul_left haar (flip hp))
    (Lp.stronglyMeasurable F).measurable (ThetaHaarUnitLevel.fixed hp hd hg) I
    (integral_mul_left_eq_self (fun x => (F x-cylinder m g x)^2) (flip hp))
  exact ⟨Q.1,Q.2.trans (mul_le_mul_of_nonneg_left B (by norm_num))⟩

theorem bound (hAP : ProgressionMangoldt) {F : G →₁[haar] ℝ} (hF : Represents residual F)
    {p : ℕ} (hp : p.Prime) :
    Integrable (fun x => (difference F hp x)^2) haar ∧
    (∫ x,(difference F hp x)^2 ∂haar) ≤ 4*multipleMass p := by
  have H (N : ℕ) := finite_bound hAP hF hp (positive p N) (free hp N)
  exact ⟨(H 0).1,ge_of_tendsto' ((limit hp).const_mul 4) (fun n => (H n).2)⟩

#print axioms bound
end
end Arxiv.«2501.03234».ThetaHaarPrimeDisplacement
