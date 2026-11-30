import FormalConjectures.Wikipedia.DirichletDivisorProblem
/-! One-sided propagation of the real divisor error by monotonicity of its unsmoothed counting function. -/
noncomputable section
open Real Finset
namespace DirichletDivisorProblem.VoronoiSmoothing

def linearCoeff : ℝ := 2*eulerMascheroniConstant-1
def mainValue (x : ℝ) := x*log x + linearCoeff*x

theorem count_mono : Monotone divisorSummatory := by
  intro x y xy
  apply sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.floor_mono xy))
  intro n _ _
  exact Nat.cast_nonneg _

theorem variation {x y : ℝ} (xp : 0 < x) (xy : x ≤ y) :
    mainValue y-mainValue x ≤ (y-x)*(log y+1+|linearCoeff|) := by
  have yp := lt_of_lt_of_le xp xy
  have E := log_le_sub_one_of_pos (div_pos yp xp)
  rw [log_div yp.ne' xp.ne'] at E
  have Q := mul_le_mul_of_nonneg_left E xp.le
  have Id : x*(y/x-1)=y-x := by field_simp
  rw [Id] at Q
  have L := mul_le_mul_of_nonneg_left (le_abs_self linearCoeff) (sub_nonneg.mpr xy)
  unfold mainValue
  linarith only [Q,L]

theorem one_sided {x y : ℝ} (xp : 0 < x) (xy : x ≤ y) :
    divisorError x ≤ divisorError y+(y-x)*(log y+1+|linearCoeff|) := by
  have E := variation xp xy
  have D := count_mono xy
  unfold mainValue linearCoeff at E
  unfold divisorError linearCoeff
  linarith

theorem around_square {u v t h : ℝ} (tp : 1 ≤ t) (hp : 0 ≤ h)
    (up : 0 < u) (uv : u ≤ v) (vt : v ≤ 2*t) (gap : v-u ≤ h) :
    divisorError (u^2) ≤ divisorError (v^2) +
      (4*t*h)*(2*log (2*t)+1+|linearCoeff|) := by
  have vp := lt_of_lt_of_le up uv
  have U : u^2 ≤ v^2 := pow_le_pow_left₀ up.le uv 2
  apply (one_sided (sq_pos_of_pos up) U).trans
  apply add_le_add_right
  have gap2 : v^2-u^2 ≤ 4*t*h := by
    calc
      _ = (v-u)*(v+u) := by ring
      _ ≤ h*(4*t) := mul_le_mul gap (by linarith) (by linarith) hp
      _ = _ := mul_comm _ _
  have L : log (v^2) ≤ 2*log (2*t) := by
    rw [log_pow]
    norm_num
    linarith [Real.log_le_log vp vt]
  have lp : 0 ≤ log (2*t) := Real.log_nonneg (by linarith)
  calc
    _ ≤ (v^2-u^2)*(2*log (2*t)+1+|linearCoeff|) :=
      mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr U)
    _ ≤ _ := mul_le_mul_of_nonneg_right gap2 (by linarith [abs_nonneg linearCoeff])

#print axioms DirichletDivisorProblem.VoronoiSmoothing.count_mono
#print axioms DirichletDivisorProblem.VoronoiSmoothing.variation
#print axioms DirichletDivisorProblem.VoronoiSmoothing.one_sided
#print axioms DirichletDivisorProblem.VoronoiSmoothing.around_square
end DirichletDivisorProblem.VoronoiSmoothing
