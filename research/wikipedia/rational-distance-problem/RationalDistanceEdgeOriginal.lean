import RationalDistanceEdgeQuartic

/-! Integer coordinates and three distances in the original Euclidean square. -/

set_option pp.fullNames true

namespace RationalDistanceProblem.Edge

open scoped EuclideanGeometry

theorem corner_squares (P : ℝ²) :
    dist P (UnitSquareCorners 0)^2=P 0^2+P 1^2 ∧
    dist P (UnitSquareCorners 1)^2=(P 0-1)^2+P 1^2 ∧
    dist P (UnitSquareCorners 3)^2=P 0^2+(P 1-1)^2 := by
  simp [UnitSquareCorners,EuclideanSpace.dist_sq_eq,Fin.sum_univ_two,Real.dist_eq,sq_abs]

theorem rational_coordinates (P : ℝ²)
    (h₀ : ¬ Irrational (dist P (UnitSquareCorners 0)))
    (h₁ : ¬ Irrational (dist P (UnitSquareCorners 1)))
    (h₃ : ¬ Irrational (dist P (UnitSquareCorners 3))) :
    ∃ x y : ℚ, P 0=(x:ℝ) ∧ P 1=(y:ℝ) := by
  obtain ⟨u,hu⟩ := not_not.mp h₀
  obtain ⟨v,hv⟩ := not_not.mp h₁
  obtain ⟨w,hw⟩ := not_not.mp h₃
  obtain ⟨ha,hb,hc⟩ := corner_squares P
  rw [← hu] at ha
  rw [← hv] at hb
  rw [← hw] at hc
  refine ⟨(u^2-v^2+1)/2,(u^2-w^2+1)/2,?_,?_⟩ <;> push_cast <;> nlinarith

private theorem integral_length {q n : ℤ} {r : ℝ} (hr : ¬ Irrational r)
    (h : ((q:ℝ)*r)^2=n) : ∃ u : ℤ, 0≤u ∧ u^2=n := by
  obtain ⟨t,ht⟩ := not_not.mp hr
  have he : ((q:ℚ)*t)^2=(n:ℚ) := by exact_mod_cast (ht ▸ h : ((q:ℝ)*(t:ℝ))^2=n)
  obtain ⟨u,hu⟩ := Rat.isSquare_intCast_iff.mp
    (show IsSquare (n:ℚ) from ⟨(q:ℚ)*t,by rw [← he,pow_two]⟩)
  exact ⟨|u|,abs_nonneg _,by rw [sq_abs,pow_two,←hu]⟩

/-- Every denominator representing the point's coordinates clears its rational vertex distances. -/
theorem original_grid (P : ℝ²) {q x y : ℤ} (hx : (q:ℝ)*P 0=x) (hy : (q:ℝ)*P 1=y)
    (hwest : 0≤x) (heast : x≤q) (habove : 0<y)
    (h₀ : ¬ Irrational (dist P (UnitSquareCorners 0)))
    (h₁ : ¬ Irrational (dist P (UnitSquareCorners 1)))
    (h₃ : ¬ Irrational (dist P (UnitSquareCorners 3))) :
    ∃ a b u : ℤ, Bottom q x y a b ∧ u^2=x^2+(q-y)^2 := by
  obtain ⟨e₀,e₁,e₃⟩ := corner_squares P
  have h₀' : ((q:ℝ)*dist P (UnitSquareCorners 0))^2=((x^2+y^2:ℤ):ℝ) := by
    push_cast; rw [mul_pow,e₀,← hx,← hy]; ring
  have h₁' : ((q:ℝ)*dist P (UnitSquareCorners 1))^2=(((q-x)^2+y^2:ℤ):ℝ) := by
    push_cast; rw [mul_pow,e₁,← hx,← hy]; ring
  have h₃' : ((q:ℝ)*dist P (UnitSquareCorners 3))^2=((x^2+(q-y)^2:ℤ):ℝ) := by
    push_cast; rw [mul_pow,e₃,← hx,← hy]; ring
  obtain ⟨a,ha,ha'⟩ := integral_length h₀ h₀'
  obtain ⟨b,hb,hb'⟩ := integral_length h₁ h₁'
  obtain ⟨u,_,hu'⟩ := integral_length h₃ h₃'
  exact ⟨a,b,u,⟨hwest,heast,habove,ha,hb,ha',hb'⟩,hu'⟩

end RationalDistanceProblem.Edge

#print axioms RationalDistanceProblem.Edge.rational_coordinates
#print axioms RationalDistanceProblem.Edge.original_grid
