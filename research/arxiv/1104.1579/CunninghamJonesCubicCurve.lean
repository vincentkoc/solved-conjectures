import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic

/-! The rational elliptic curve associated with cubic Jones coefficients. -/
namespace CunninghamChain.JonesCubicCurve
open WeierstrassCurve.Affine
noncomputable section

def curve : WeierstrassCurve.Affine ℚ := ⟨0,0,0,6,-11⟩

theorem on_curve {x y : ℚ} (eq : y^2=x^3+6*x-11) : curve.Nonsingular x y := by
  rw [nonsingular_iff',equation_iff]
  simp only [curve,zero_mul,add_zero]
  refine ⟨by linarith only [eq],Or.inl ?_⟩
  nlinarith [sq_nonneg x]

def P : curve.Point := .some 2 3 (on_curve (by norm_num))
def P2 : curve.Point := .some 5 (-12) (on_curve (by norm_num))
def P3 : curve.Point := .some 18 77 (on_curve (by norm_num))
def P4 : curve.Point := .some (89/64) (-93/512) (on_curve (by norm_num))

theorem twice : P+P=P2 := by
  unfold P P2
  rw [Point.add_self_of_Y_ne (by norm_num [curve,negY])]
  norm_num [addX,addY,negAddY,negY,slope,curve]

theorem thrice : P2+P=P3 := by
  unfold P2 P P3
  rw [Point.add_of_X_ne (by norm_num : (5:ℚ)≠2)]
  norm_num [addX,addY,negAddY,negY,slope,curve]

theorem four : P2+P2=P4 := by
  unfold P2 P4
  rw [Point.add_self_of_Y_ne (by norm_num [curve,negY])]
  norm_num [addX,addY,negAddY,negY,slope,curve]

#print axioms twice
#print axioms thrice
#print axioms four
end
end CunninghamChain.JonesCubicCurve
