import Green40ShapiroCoveringBound

/-! # Explicit parameters for the binary arbitrary-cover bound

Shapiro chooses y = 1 + R log R and x = R log y + 2 log R.
We retain the real-valued envelope before replacing its lower-order terms
by numerical constants.
-/

open Filter Topology Green40 Green40ShapiroCoveringBound
open scoped ENNReal

namespace Green40CoveringRadiusEnvelope

noncomputable def leading (r : ℝ) := Real.log r + Real.log (Real.log r)
noncomputable def remainderTerm (r : ℝ) :=
  Real.log (1+1/(r*Real.log r)) + 2*Real.log r/r
noncomputable def multiplier (r : ℝ) := Real.exp (1/Real.log r)/(1-(1/r)^2)
noncomputable def envelope (r : ℝ) := r*(leading r+remainderTerm r)*multiplier r

theorem parameter_witness {R : ℕ} (hr : 1<R) :
    ∃ x y : ℝ, 0<x ∧ 1<y ∧ Real.exp (-x)*y^R<1 ∧ bound R x y ≤ envelope R := by
  let r : ℝ := R
  have r1 : 1<r := by dsimp [r]; exact_mod_cast hr
  have rp : 0<r := zero_lt_one.trans r1
  have lp := Real.log_pos r1
  let y := 1+r*Real.log r
  let x := r*Real.log y+2*Real.log r
  have y1 : 1<y := by dsimp [y]; linarith [mul_pos rp lp]
  have yp := zero_lt_one.trans y1
  have xp : 0<x := by dsimp [x]; positivity [Real.log_pos y1]
  have inv : 0<1/r := by positivity
  have small : (1/r)^2<1 := pow_lt_one₀ inv.le ((div_lt_one rp).mpr r1) (by norm_num)
  have expid : Real.exp (-x)*y^R = (1/r)^2 := by
    have ey : Real.exp (r*Real.log y)=y^R := by
      change Real.exp ((R:ℝ)*Real.log y)=_
      rw [Real.exp_nat_mul,Real.exp_log yp]
    have er : Real.exp (2*Real.log r)=r^2 := by rw [two_mul,Real.exp_add,Real.exp_log rp,pow_two]
    rw [show x = r*Real.log y+2*Real.log r from rfl,Real.exp_neg,Real.exp_add,ey,er]
    field_simp
  have con := expid.trans_lt small
  have ypow : (y/(y-1))^R ≤ Real.exp (1/Real.log r) := by
    let h := 1/(r*Real.log r)
    have eq : y/(y-1)=h+1 := by dsimp [y,h]; field_simp; ring
    rw [eq]
    calc
      (h+1)^R ≤ (Real.exp h)^R := pow_le_pow_left₀ (by dsimp [h]; positivity) (Real.add_one_le_exp _) _
      _ = Real.exp (1/Real.log r) := by
        rw [← Real.exp_nat_mul]
        congr 1
        change r*(1/(r*Real.log r))=_
        field_simp
  have logy : Real.log y = leading r+Real.log (1+1/(r*Real.log r)) := by
    have eq : y=(r*Real.log r)*(1+1/(r*Real.log r)) := by dsimp [y]; field_simp; ring
    rw [eq,Real.log_mul (mul_pos rp lp).ne' (by positivity),Real.log_mul rp.ne' lp.ne']
    rfl
  refine ⟨x,y,xp,y1,con,?_⟩
  calc
    bound R x y ≤ x*Real.exp (1/Real.log r)/(1-(1/r)^2) := by
      unfold bound
      rw [expid]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ypow xp.le) (sub_nonneg.mpr small.le)
    _ = envelope r := by
      unfold envelope multiplier remainderTerm x
      rw [logy]
      field_simp
      ring

theorem envelope_bound {R : ℕ} (hr : 1<R) :
    limsup (fun n => minDensityFinset n R) atTop ≤ ENNReal.ofReal (envelope R) := by
  obtain ⟨x,y,hx,hy,con,cap⟩ := parameter_witness hr
  exact (length_bound R hx hy con).trans (ENNReal.ofReal_le_ofReal cap)

theorem liminf_envelope {R : ℕ} (hr : 1<R) :
    f_tilde R ≤ ENNReal.ofReal (envelope R) :=
  (liminf_le_limsup (f:=atTop) (u:=fun n => minDensityFinset n R)).trans (envelope_bound hr)

#print axioms parameter_witness
#print axioms envelope_bound
#print axioms liminf_envelope

end Green40CoveringRadiusEnvelope
