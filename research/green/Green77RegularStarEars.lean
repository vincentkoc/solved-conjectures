import Green77TourTriangleMinimum

/-! The ordered-ear profile is attained by each nonzero regular winding
step. Unit steps modulo the number of vertices give injective tours. -/

open Green77TourTriangleMinimum Green77ChordTurnPerimeter Green77EarChordIdentity
  NormedSpace
open scoped EuclideanGeometry

namespace Green77RegularStarEars

variable {n : ℕ} [NeZero n]

noncomputable def point (q i : ZMod n) : ℝ² :=
  Complex.orthonormalBasisOneI.repr (ZMod.stdAddChar (i*q))

noncomputable def chord (q : ZMod n) : ℝ := ‖ZMod.stdAddChar q-1‖

theorem phase_norm (i : ZMod n) : ‖ZMod.stdAddChar i‖=1 := by
  rw [ZMod.stdAddChar_apply]
  exact Circle.norm_coe _

theorem on_circle (q i : ZMod n) : ‖point q i‖=1 := by
  simpa only [point,LinearIsometryEquiv.norm_map] using phase_norm (i*q)

theorem injective (q : (ZMod n)ˣ) : Function.Injective (point (q:ZMod n)) := by
  intro a b h
  have e := ZMod.injective_stdAddChar (Complex.orthonormalBasisOneI.repr.injective h)
  simpa [mul_assoc] using congrArg (fun z : ZMod n => z*(↑q⁻¹:ZMod n)) e

theorem chord_pos {q : ZMod n} (hq : q≠0) : 0<chord q := by
  apply norm_pos_iff.mpr (sub_ne_zero.mpr _)
  rw [← (ZMod.stdAddChar (N:=n)).map_zero_eq_one]
  exact ZMod.injective_stdAddChar.ne hq

theorem advance (q i : ZMod n) :
    ZMod.stdAddChar (next i*q) = ZMod.stdAddChar (i*q)*ZMod.stdAddChar q := by
  simp only [next,Equiv.coe_addRight,add_mul,one_mul,AddChar.map_add_eq_mul]

theorem edge_formula (q i : ZMod n) :
    edge next (point q) i = Complex.orthonormalBasisOneI.repr
      (ZMod.stdAddChar (i*q)*(ZMod.stdAddChar q-1)) := by
  simp only [edge,point,advance,← map_sub]
  congr 1
  ring

theorem length (q i : ZMod n) : ‖edge next (point q) i‖ = chord q := by
  rw [edge_formula,LinearIsometryEquiv.norm_map,norm_mul,phase_norm,one_mul,chord]

theorem turn_length {q : ZMod n} (hq : q≠0) (i : ZMod n) :
    turn next (point q) i = chord q := by
  obtain ⟨j,rfl⟩ := (next (n:=n)).surjective i
  simp only [turn,Equiv.symm_apply_apply,dir,NormedSpace.normalize,length,← smul_sub,norm_smul]
  rw [edge_formula,edge_formula,← map_sub,LinearIsometryEquiv.norm_map,advance]
  have fac (a r : ℂ) : a*(r-1)-a*r*(r-1) = a*(r-1)*(-(r-1)) := by ring
  rw [fac,norm_mul,norm_mul,norm_neg,phase_norm,one_mul,← chord,Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (chord_pos hq).le)]
  field_simp [(chord_pos hq).ne']

theorem attained {q : ZMod n} (hq : q≠0) (i : ZMod n) :
    (2*area next (point q) i)^2 = (chord q)^6*(1-(chord q)^2/4) := by
  have reg (j : ZMod n) : edge next (point q) j≠0 :=
    norm_ne_zero_iff.mp (by rw [length]; exact (chord_pos hq).ne')
  rw [squared _ _ reg,length,length,turn_length hq]
  ring

end Green77RegularStarEars
