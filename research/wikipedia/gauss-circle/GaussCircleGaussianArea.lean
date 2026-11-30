import GaussCircleGaussianBracket
/-! The smoothed area is determined exactly by the mass and second moment. -/
noncomputable section
open MeasureTheory Real
namespace GaussCircleProblem.GaussianBracket

theorem shifted_square {δ : ℝ} (R : ℝ) (iw : Integrable (weight δ))
    (mass : ∫ u,weight δ u=1) (i2 : Integrable fun u => weight δ u*u^2)
    (ish : Integrable fun u => weight δ u*(R+u)^2) :
    (∫ u,weight δ u*(R+u)^2)=R^2+∫ u,weight δ u*u^2 := by
  let g := fun u : ℝ => weight δ u*(R+u)^2
  have norm (u : ℝ) : g u+g (-u)=2*R^2*weight δ u+2*(weight δ u*u^2) := by
    have even : weight δ (-u)=weight δ u := by simp [weight]
    simp only [g,even];ring
  have e : (∫ u,g u)+(∫ u,g u)=2*R^2+2*(∫ u,weight δ u*u^2) := by
    calc
      _ = (∫ u,g u)+(∫ u,g (-u)) := by rw [integral_neg_eq_self]
      _ = ∫ u,g u+g (-u) := (integral_add ish ish.comp_neg).symm
      _ = ∫ u,2*R^2*weight δ u+2*(weight δ u*u^2) := by simp_rw [norm]
      _ = _ := by rw [integral_add (iw.const_mul _) (i2.const_mul _),integral_const_mul,integral_const_mul,mass,mul_one]
  change (∫ u,g u)=_
  linarith

#print axioms GaussCircleProblem.GaussianBracket.shifted_square
end GaussCircleProblem.GaussianBracket
