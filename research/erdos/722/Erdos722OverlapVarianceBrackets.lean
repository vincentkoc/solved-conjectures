import Erdos722ClosedOverlapVariance

/-! Sharp rational brackets for the second-order correction and a lower bound for the mean. -/
namespace Erdos722.GlobalOverlap
noncomputable section

theorem denominator_pos {x : ℝ} (h : 10≤x) : 0<denominator x := by
  unfold denominator
  exact mul_pos (mul_pos (mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)) (by linarith)) (by linarith)

theorem correction_pos {x : ℝ} (h : 10≤x) : 0<correction x := by
  apply div_pos _ (denominator_pos h)
  let y := x-10
  have yn : 0≤y := by dsimp [y];linarith
  have eq : numerator x=12192+9368*y+2684*y^2+340*y^3+16*y^4 := by unfold numerator;dsimp [y];ring
  rw [eq];positivity

theorem correction_sandwich {x : ℝ} (h : 17≤x) :
    16/(x-9)^2<correction x ∧ correction x<16/(x-10)^2 := by
  let y := x-17
  have yn : 0≤y := by dsimp only [y];linarith
  have lo : numerator x*(x-9)^2-16*denominator x=
      253440+167360*y+38816*y^2+4140*y^3+208*y^4+4*y^5 := by unfold numerator denominator;dsimp only [y];ring
  have hi : 16*denominator x-numerator x*(x-10)^2=
      5211360+2344420*y+416856*y^2+36736*y^3+1608*y^4+28*y^5 := by unfold numerator denominator;dsimp only [y];ring
  have dp := denominator_pos (by linarith only [h] : 10≤x)
  have p9 : 0<x-9 := by linarith
  have p10 : 0<x-10 := by linarith
  unfold correction
  rw [div_lt_div_iff₀ (sq_pos_of_pos p9) dp,div_lt_div_iff₀ dp (sq_pos_of_pos p10)]
  constructor
  · apply sub_pos.mp;rw [lo];positivity
  · apply sub_pos.mp;rw [hi];positivity

theorem mean5_lower {x : ℝ} (h : 10≤x) : x/30<mean5 x := by
  have p : 0<(x-3)*(x-4) := mul_pos (by linarith) (by linarith)
  have gap := mul_pos (show 0<x by linarith) (show 0<4*x-10 by linarith)
  unfold mean5 blocks5 density5
  rw [←mul_div_assoc,lt_div_iff₀ p]
  linarith only [gap]

#print axioms denominator_pos
#print axioms correction_pos
#print axioms correction_sandwich
#print axioms mean5_lower
end
end Erdos722.GlobalOverlap
