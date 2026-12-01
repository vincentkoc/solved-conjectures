import RationalDistanceEdgePolynomial
import RationalDistanceEdgeRepulsion

/-! Common denominators and the edge bounds on four-distance points of the canonical unit square. -/

set_option pp.fullNames true

namespace RationalDistanceProblem.Edge

open scoped EuclideanGeometry

theorem common_denominator (P : ℝ²)
    (h : ∀ i, ¬ Irrational (dist P (UnitSquareCorners i))) :
    ∃ (q x y : ℤ), 0<q ∧ (q:ℝ)*P 0=x ∧ (q:ℝ)*P 1=y := by
  obtain ⟨u,v,hu,hv⟩ := rational_coordinates P (h 0) (h 1) (h 3)
  refine ⟨(u.den:ℤ)*v.den,u.num*v.den,v.num*u.den,?_,?_,?_⟩
  · exact mul_pos (by exact_mod_cast u.den_pos) (by exact_mod_cast v.den_pos)
  · rw [hu,Rat.cast_def]
    have hd : (u.den:ℝ)≠0 := by exact_mod_cast u.den_nz
    push_cast
    field_simp
  · rw [hv,Rat.cast_def]
    have hd : (v.den:ℝ)≠0 := by exact_mod_cast v.den_nz
    push_cast
    field_simp

/-- In a fixed central part of the edge the normalized squared height has a logarithmic lower bound. -/
theorem compact_repulsion (P : ℝ²) {C : ℝ} (hC : 0≤C) (H : QuarticHeightEstimate C)
    {M q x y : ℤ} (hq : 0<q) (hx : (q:ℝ)*P 0=x) (hy : (q:ℝ)*P 1=y)
    (hwest : 0≤x) (heast : x≤q) (habove : 0<y)
    (hM : 0≤M) (hcompact : q≤M*min x (q-x))
    (h : ∀ i, ¬ Irrational (dist P (UnitSquareCorners i))) :
    Real.log (q:ℝ) ≤ (2*C*10^12800)*((M:ℝ)*(y:ℝ)^2/q)^76800 := by
  let d := min x (q-x)
  have hd : 0≤d := le_min hwest (sub_nonneg.mpr heast)
  have hdr : (0:ℝ)≤d := by exact_mod_cast hd
  have hmr : (0:ℝ)≤M := by exact_mod_cast hM
  have hqr : (0:ℝ)<q := by exact_mod_cast hq
  have hmul : (q:ℝ)≤(M:ℝ)*(d:ℝ) := by exact_mod_cast hcompact
  have hlog : 0≤Real.log (q:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤q by omega))
  have hb := original_log_repulsion P hC H hq hx hy hwest heast habove (h 0) (h 1) (h 3)
  change Real.log (q:ℝ)*(d:ℝ)^76800 ≤ _ at hb
  rw [div_pow,mul_div_assoc',le_div_iff₀ (pow_pos hqr _)]
  calc
    _ ≤ Real.log (q:ℝ)*((M:ℝ)*(d:ℝ))^76800 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hqr.le hmul _) hlog
    _ = (M:ℝ)^76800*(Real.log (q:ℝ)*(d:ℝ)^76800) := by
      rw [mul_pow]; ac_rfl
    _ ≤ (M:ℝ)^76800*((2*C*10^12800)*((y:ℝ)^2)^76800) :=
      mul_le_mul_of_nonneg_left hb (pow_nonneg hmr _)
    _ = _ := by
      rw [mul_pow (M:ℝ) ((y:ℝ)^2)]
      exact mul_left_comm _ _ _

end RationalDistanceProblem.Edge

#print axioms RationalDistanceProblem.Edge.common_denominator
#print axioms RationalDistanceProblem.Edge.compact_repulsion
