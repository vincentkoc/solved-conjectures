import RationalDistanceEdgeDiscriminant

/-! An elementary height bound for a quartic with square leading coefficient. -/

set_option pp.fullNames true

namespace RationalDistanceProblem.Edge

private theorem square_gap {U V : ℤ} (hU : 0<U) (h : |V^2-U^2| < U) : V^2=U^2 := by
  by_contra hn
  have hdiff : |V|-U ≠ 0 := by
    intro he
    exact hn (by rw [← sq_abs V, sub_eq_zero.mp he])
  have hf : V^2-U^2=(|V|-U)*(|V|+U) := by rw [← sq_abs V]; ring
  rw [hf,abs_mul,abs_of_nonneg (by linarith [abs_nonneg V] : 0≤|V|+U)] at h
  nlinarith [Int.one_le_abs hdiff,abs_nonneg V,
    mul_nonneg (show 0 ≤ abs (|V|-U)-1 by linarith [Int.one_le_abs hdiff])
      (show 0≤|V|+U by linarith [abs_nonneg V])]

private theorem quadratic_dominates {A B C L J y : ℤ} (hA : 0<A)
    (hy : |B|+|C|+|L|+|J|+2<y) :
    |L*y+J| < A*y^2+B*y+C := by
  have hypos : 1≤y := by linarith [abs_nonneg B, abs_nonneg C, abs_nonneg L, abs_nonneg J]
  have h₁ := mul_le_mul_of_nonneg_right (neg_abs_le B) (by omega : 0≤y)
  have h₂ := mul_le_mul_of_nonneg_right (show |B|+|L|+|C|+|J|+1≤y by omega) (by omega : 0≤y)
  have h₃ := mul_nonneg (show 0≤A-1 by omega) (sq_nonneg y)
  have h₄ := mul_nonneg (add_nonneg (abs_nonneg C) (abs_nonneg J)) (show 0≤y-1 by omega)
  have habs : |L*y+J|≤|L| *y+|J| := by
    simpa [abs_mul,abs_of_nonneg (by omega : 0≤y)] using abs_add_le (L*y) J
  nlinarith only [hypos,h₁,h₂,h₃,h₄,habs,neg_abs_le C]

private theorem disc_scaled (a b c d e t : ℤ) :
    disc₄ (t*a) (t*b) (t*c) (t*d) (t*e)=t^6*disc₄ a b c d e := by unfold disc₄; ring

private theorem disc_square (u v w : ℤ) :
    disc₄ (u^2) (2*u*v) (v^2+2*u*w) (2*v*w) (w^2)=0 := by unfold disc₄; ring

/-- Explicit bound from clearing denominators in the quadratic part of the square root. -/
def rungeBound (s b c d e : ℤ) : ℤ :=
  let D := 8*s^3
  let B := 4*s^2*b
  let C := 4*s^2*c-b^2
  |B|+|C|+|D^2*d-2*B*C|+|D^2*e-C^2|+2

theorem square_leading_bound {s b c d e y z : ℤ} (hs : 0<s)
    (hdisc : disc₄ (s^2) b c d e ≠ 0)
    (hz : z^2=s^2*y^4+b*y^3+c*y^2+d*y+e) : y ≤ rungeBound s b c d e := by
  let D := 8*s^3
  let A := D*s
  let B := 4*s^2*b
  let C := 4*s^2*c-b^2
  let L := D^2*d-2*B*C
  let J := D^2*e-C^2
  have hD : 0<D := by dsimp [D]; positivity
  have hA : 0<A := mul_pos hD hs
  have ha : D^2*s^2=A^2 := by dsimp [A]; ring
  have hb : D^2*b=2*A*B := by dsimp [A,B,D]; ring
  have hc : D^2*c=B^2+2*A*C := by dsimp [A,B,C,D]; ring
  have hlin : (D*z)^2-(A*y^2+B*y+C)^2=L*y+J := by
    dsimp [L,J,A,B,C,D]
    linear_combination (8*s^3)^2*hz
  by_contra! hy
  change |B|+|C|+|L|+|J|+2<y at hy
  have hdom := quadratic_dominates hA hy
  have hU : 0<A*y^2+B*y+C := lt_of_le_of_lt (abs_nonneg _) hdom
  have hzero : L*y+J=0 := by
    rw [← hlin,sub_eq_zero]
    exact square_gap hU (hlin ▸ hdom)
  by_cases hl : L=0
  · have hj : J=0 := by simpa [hl] using hzero
    have hd : D^2*d=2*B*C := sub_eq_zero.mp hl
    have he : D^2*e=C^2 := sub_eq_zero.mp hj
    have hn := disc_scaled (s^2) b c d e (D^2)
    rw [ha,hb,hc,hd,he,disc_square] at hn
    exact (mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hD.ne')) hdisc) hn.symm
  · have he : |L| *y=|J| := by
      have ht : L*y= -J := by linarith
      have hyy : 0≤y := by linarith [abs_nonneg B,abs_nonneg C,abs_nonneg L,abs_nonneg J]
      simpa [abs_mul,abs_of_nonneg hyy] using congrArg abs ht
    have hyj : |J| <y := by linarith [abs_nonneg B,abs_nonneg C,abs_nonneg L]
    have hypos : 0≤y := by linarith [abs_nonneg J]
    nlinarith [mul_nonneg (show 0≤|L|-1 by linarith [Int.one_le_abs hl]) hypos]

end RationalDistanceProblem.Edge

#print axioms RationalDistanceProblem.Edge.square_leading_bound
