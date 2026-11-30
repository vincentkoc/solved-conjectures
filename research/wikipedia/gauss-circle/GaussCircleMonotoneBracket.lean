import GaussCircleGaussianBracket
/-! Two translated Gaussian averages bound a monotone function without a tail loss. -/
noncomputable section
open MeasureTheory Real
open scoped Real
namespace GaussCircleProblem.GaussianBracket

theorem negative_shift {δ : ℝ} (hd : 0<δ) (F : ℝ → ℝ) (mono : Monotone F) (R u : ℝ) :
    (weight δ (u+δ)-Real.exp (-π)*weight δ u)*(F (R+u)-F R) ≤ 0 := by
  have m : Monotone (fun x : ℝ => -F (-x)) := fun _ _ h => neg_le_neg (mono (neg_le_neg h))
  have h := signed_weight hd _ m (-R) (-u)
  have even (z:ℝ) : weight δ (-z)=weight δ z := by simp [weight]
  rw [show -u-δ= -(u+δ) by ring,even,even] at h
  simp only [neg_add_rev,neg_neg] at h
  rw [add_comm u R] at h
  linear_combination h

theorem integral_exchange {δ : ℝ} (F : ℝ → ℝ) (R a : ℝ)
    (iw : Integrable (weight δ)) (mass : ∫ u,weight δ u=1)
    (iF : ∀ t : ℝ,Integrable (fun u => weight δ u*F (t+u))) :
    ∫ u,(weight δ (u-a)-Real.exp (-π)*weight δ u)*(F (R+u)-F R) =
      average δ F (R+a)-Real.exp (-π)*average δ F R-(1-Real.exp (-π))*F R := by
  let c := Real.exp (-π)
  have is : Integrable (fun u => weight δ (u-a)*F (R+u)) := by
    have h := (iF (R+a)).comp_sub_right a
    have add (u : ℝ) : R+a+(u-a)=R+u := by ring
    simpa only [add] using h
  have iw' := iw.comp_sub_right a
  have left : Integrable (fun u => weight δ (u-a)*F (R+u)-c*(weight δ u*F (R+u))) := is.sub ((iF R).const_mul c)
  have right : Integrable (fun u => (weight δ (u-a)-c*weight δ u)*F R) := (iw'.sub (iw.const_mul c)).mul_const (F R)
  have ex (u : ℝ) : (weight δ (u-a)-c*weight δ u)*(F (R+u)-F R)=
      (weight δ (u-a)*F (R+u)-c*(weight δ u*F (R+u))) -
        (weight δ (u-a)-c*weight δ u)*F R := by ring
  change ∫ u,(weight δ (u-a)-c*weight δ u)*(F (R+u)-F R)=_
  simp_rw [ex]
  rw [integral_sub left right,integral_sub is ((iF R).const_mul c),integral_const_mul,
    integral_mul_const,integral_sub iw' (iw.const_mul c),integral_const_mul,
    integral_sub_right_eq_self,mass,shift_average]
  change _=average δ F (R+a)-c*average δ F R-(1-c)*F R
  simp [average]

theorem bracket {δ : ℝ} (hd : 0<δ) (F : ℝ → ℝ) (mono : Monotone F) (R : ℝ)
    (iw : Integrable (weight δ)) (mass : ∫ u,weight δ u=1)
    (iF : ∀ t : ℝ,Integrable (fun u => weight δ u*F (t+u))) :
    average δ F (R-δ)-Real.exp (-π)*average δ F R ≤ (1-Real.exp (-π))*F R ∧
    (1-Real.exp (-π))*F R ≤ average δ F (R+δ)-Real.exp (-π)*average δ F R := by
  constructor
  · have h := integral_nonpos (μ:=volume) (negative_shift hd F mono R)
    have w := integral_exchange F R (-δ) iw mass iF
    simp only [sub_neg_eq_add,←sub_eq_add_neg] at w
    linarith
  · have h : 0 ≤ ∫ u,(weight δ (u-δ)-Real.exp (-π)*weight δ u)*(F (R+u)-F R) := integral_nonneg (signed_weight hd F mono R)
    rw [integral_exchange F R δ iw mass iF] at h
    linarith

#print axioms GaussCircleProblem.GaussianBracket.negative_shift
#print axioms GaussCircleProblem.GaussianBracket.integral_exchange
#print axioms GaussCircleProblem.GaussianBracket.bracket
end GaussCircleProblem.GaussianBracket
