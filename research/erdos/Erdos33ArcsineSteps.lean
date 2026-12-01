import FormalConjectures.ErdosProblems.«33»
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Two elementary one-sided quadrature estimates for square completion.
Consecutive radii use the chord inequality for sine. On the target side
the increments of a square root telescope. -/

open Real

namespace Erdos33ArcsineSteps

theorem chord {u v : ℝ} (hu : 0 ≤ u) (uv : u ≤ v) (hv : v ≤ 1) :
    v-u ≤ (arcsin v-arcsin u)*cos (arcsin u) := by
  let z := arcsin v-arcsin u
  have zp : 0 ≤ z := sub_nonneg.mpr (arcsin_le_arcsin uv)
  have h1 := sin_arcsin (show -1 ≤ u by linarith) (uv.trans hv)
  have h2 := sin_arcsin (show -1 ≤ v by linarith) hv
  have eq : v=u*cos z+cos (arcsin u)*sin z := by
    calc
      v = sin (arcsin u+z) := by dsimp [z];rw [add_sub_cancel, h2]
      _ = _ := by rw [sin_add,h1]
  have a := mul_le_mul_of_nonneg_left (cos_le_one z) hu
  have b := mul_le_mul_of_nonneg_left (sin_le zp) (cos_arcsin_nonneg u)
  change v-u ≤ z*cos (arcsin u)
  linarith

noncomputable def mass (Y t : ℝ) := 1/sqrt (Y-t^2)
noncomputable def angle (Y t : ℝ) := arcsin (t/sqrt Y)

theorem radial_step {Y x y : ℝ} (xp : 0 ≤ x) (xy : x ≤ y) (inside : y^2<Y) :
    (y-x)*mass Y x ≤ angle Y y-angle Y x := by
  let R := sqrt Y
  have yp : 0 ≤ y := xp.trans xy
  have Yp : 0 < Y := (sq_nonneg y).trans_lt inside
  have rp : 0 < R := sqrt_pos.2 Yp
  have rs : R^2=Y := sq_sqrt Yp.le
  have yr : y ≤ R := by nlinarith only [inside,rs,rp.le]
  have xv : x/R ≤ y/R := div_le_div_of_nonneg_right xy rp.le
  have h := chord (div_nonneg xp rp.le) xv ((div_le_one rp).mpr yr)
  have insideX : x^2<Y := (pow_le_pow_left₀ xp xy 2).trans_lt inside
  have cs : R*cos (arcsin (x/R))=sqrt (Y-x^2) := by
    rw [cos_arcsin]
    calc
      R*sqrt (1-(x/R)^2) = sqrt (R^2*(1-(x/R)^2)) := by rw [sqrt_mul (sq_nonneg R),sqrt_sq rp.le]
      _ = _ := by congr 1;field_simp; nlinarith only [rs]
  have hc := mul_le_mul_of_nonneg_right h rp.le
  have left : (y/R-x/R)*R=y-x := by field_simp
  have right : (arcsin (y/R)-arcsin (x/R))*cos (arcsin (x/R))*R =
      (arcsin (y/R)-arcsin (x/R))*sqrt (Y-x^2) := by rw [←cs];ring
  rw [left,right] at hc
  change (y-x)*(1/sqrt (Y-x^2)) ≤ _
  rw [mul_one_div]
  exact (div_le_iff₀ (sqrt_pos.2 (sub_pos.mpr insideX))).mpr hc

noncomputable def target (Y t : ℝ) := 1/sqrt (Y-t)

theorem target_step {Y x y : ℝ} (xy : x ≤ y) (inside : y<Y) :
    2*(sqrt (Y-x)-sqrt (Y-y)) ≤ (y-x)*target Y y := by
  have sy := sqrt_pos.2 (sub_pos.mpr inside)
  have sx := sqrt_nonneg (Y-x)
  have le := sqrt_le_sqrt (show Y-y ≤ Y-x by linarith)
  have xx := sq_sqrt (show 0 ≤ Y-x by linarith)
  have yy := sq_sqrt (show 0 ≤ Y-y by linarith)
  unfold target
  rw [mul_one_div,le_div_iff₀ sy]
  nlinarith only [xx,yy,sq_nonneg (sqrt (Y-x)-sqrt (Y-y))]

end Erdos33ArcsineSteps
