import Green32LogMenuScale

/-! # The constant for the menu of every nonzero cyclic direction -/

namespace Green32SquareRootDilates

open Filter Real Green32LogMenuScale
open scoped Topology

noncomputable def scale (p : ℕ) := ((p:ℝ)/p.sqrt)*logMass p (p-1)
noncomputable def unitLength (p : ℕ) := sqrt (p:ℝ)*log p

theorem ratio : Tendsto (fun p : ℕ => scale p / unitLength p) atTop (𝓝 (3/2:ℝ)) := by
  have nt := tendsto_natCast_atTop_atTop (R := ℝ)
  have logt := tendsto_log_atTop.comp nt
  have root : Tendsto (fun p : ℕ => (p.sqrt:ℝ)/sqrt p) atTop (𝓝 1) := by
    simpa only [Function.comp_def,nat_floor_real_sqrt_eq_nat_sqrt] using
      (tendsto_nat_floor_div_atTop (R := ℝ)).comp (tendsto_sqrt_atTop.comp nt)
  have pred : Tendsto (fun p : ℕ => ((p-1:ℕ):ℝ)/p) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_const_nhds.div_atTop (a := (1:ℝ)) nt)
    rw [sub_zero (1:ℝ)] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with p hp
    rw [Nat.cast_sub hp,Nat.cast_one];field_simp
  have product := root.mul pred
  rw [one_mul] at product
  have logratio := (Real.continuousAt_log (by norm_num : (1:ℝ)≠0)).tendsto.comp product
  rw [log_one] at logratio
  have frac := logratio.div_atTop logt
  have plain : Tendsto (fun p : ℕ => logMass p (p-1)/log p) atTop (𝓝 (3/2:ℝ)) := by
    have h := frac.add (tendsto_const_nhds (x := (3/2:ℝ)))
    rw [zero_add] at h;apply h.congr'
    filter_upwards [eventually_ge_atTop (4:ℕ)] with p hp
    have pp : 0<(p:ℝ) := Nat.cast_pos.mpr (by omega)
    have kp : 0<(p.sqrt:ℝ) := Nat.cast_pos.mpr (Nat.sqrt_pos.mpr (by omega))
    have predp : 0<((p-1:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
    have spos := Real.sqrt_pos.mpr pp
    have lg := Real.log_pos (show 1<(p:ℝ) by exact_mod_cast (by omega : 1<p))
    dsimp only [Function.comp_apply,Pi.mul_apply,Pi.div_apply,Pi.add_apply,logMass]
    rw [log_mul (div_ne_zero kp.ne' spos.ne') (div_ne_zero predp.ne' pp.ne'),
      log_div kp.ne' spos.ne',log_div predp.ne' pp.ne',log_mul kp.ne' predp.ne',log_sqrt pp.le]
    field_simp;ring
  have h := (root.inv₀ (by norm_num)).mul plain
  norm_num only [inv_one,one_mul] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (4:ℕ)] with p hp
  have pp : 0<(p:ℝ) := Nat.cast_pos.mpr (by omega)
  have sq := Real.sq_sqrt pp.le
  have kp : 0<(p.sqrt:ℝ) := Nat.cast_pos.mpr (Nat.sqrt_pos.mpr (by omega))
  have sp := Real.sqrt_pos.mpr pp
  dsimp only [Pi.inv_apply,Pi.mul_apply,scale,unitLength]
  field_simp; rw [sq];ring

theorem unit_pos {p : ℕ} (hp : 1<p) : 0<unitLength p := by
  have one : 1<(p:ℝ) := by exact_mod_cast hp
  exact mul_pos (Real.sqrt_pos.mpr (by linarith)) (Real.log_pos one)

end Green32SquareRootDilates

#print axioms Green32SquareRootDilates.ratio
