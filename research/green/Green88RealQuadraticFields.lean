import Green88PolarSecantSeparation

/-! Real polynomials of total degree at most two, with unrestricted matrix coefficients. -/

namespace Green88RealQuadraticFields

open Green88QuadraticGradientColours Green88ComparableSliceSecants Green88PolarSecantSeparation

structure Quad where
  const : ℝ
  lin : Point
  mat : Fin 3 → Fin 3 → ℝ

def eval (Q : Quad) (x : Point) : ℝ :=
  Q.const + ∑ i, Q.lin i * x i + ∑ i, ∑ j, Q.mat i j * x i * x j

def deriv (Q : Quad) (x : Point) (i : Fin 3) : ℝ :=
  Q.lin i + ∑ j, (Q.mat i j + Q.mat j i) * x j

theorem quadratic_secants (Q : Quad) : quadraticSecants (eval Q) (deriv Q) := by
  intro x y
  simp [secant, eval, deriv, Fin.sum_univ_three]
  ring

def twisted (Q : Quad) (c : ℝ) (x : Point) : ℝ :=
  eval Q x + c * x 0 * x 1 * x 2

def twistDeriv (Q : Quad) (c : ℝ) (x : Point) : Point :=
  deriv Q x + ![c * x 1 * x 2, c * x 0 * x 2, c * x 0 * x 1]

def firstPartial (Q : Quad) (c : ℝ) : Quad where
  const := Q.lin 0
  lin := fun j => Q.mat 0 j + Q.mat j 0
  mat i j := if i = 1 ∧ j = 2 then c else 0

theorem firstPartial_eval (Q : Quad) (c : ℝ) (x : Point) :
    eval (firstPartial Q c) x = twistDeriv Q c x 0 := by
  simp [eval, firstPartial, twistDeriv, deriv, Fin.sum_univ_three]

theorem firstPartial_nontrivial (Q : Quad) {c : ℝ} (hc : c ≠ 0) :
    ∃ z, eval (firstPartial Q c) z ≠ 0 := by
  by_contra! h
  have h00 := h ![0,0,0]
  have h01 := h ![0,0,1]
  have h10 := h ![0,1,0]
  have h11 := h ![0,1,1]
  simp [eval, firstPartial, Fin.sum_univ_three] at h00 h01 h10 h11
  exact hc (by linarith)

end Green88RealQuadraticFields

#print axioms Green88RealQuadraticFields.Quad
#print axioms Green88RealQuadraticFields.eval
#print axioms Green88RealQuadraticFields.deriv
#print axioms Green88RealQuadraticFields.quadratic_secants
#print axioms Green88RealQuadraticFields.twisted
#print axioms Green88RealQuadraticFields.twistDeriv
#print axioms Green88RealQuadraticFields.firstPartial
#print axioms Green88RealQuadraticFields.firstPartial_eval
#print axioms Green88RealQuadraticFields.firstPartial_nontrivial
