import Green33OddResidualErrors

/-! Near equality makes the difference count and the residual size close to √k,
and forces the residual pairs into the symmetric target. -/
namespace Green33OddResidual

private theorem counts_near {s u D V P : ℝ} (sp : 2048≤s) (up : 0<u) (dn : 0≤D)
    (vn : 0≤V) (vc : V≤u^2) (low : (1-tolerance)*s^2*u≤P) (prod : P≤D*V)
    (budget : D^2+V≤(2+tolerance)*s^2) :
    0.999998*s≤u ∧ u≤1.00001*s ∧ D≤1.00001*u ∧ 0.99997*u^3≤P ∧ s^2≤1.001*u^2 := by
  let w := Real.sqrt V
  have wn : 0≤w := Real.sqrt_nonneg _
  have ws : w^2=V := Real.sq_sqrt vn
  have wu : w≤u := nonneg_le_nonneg_of_sq_le_sq up.le (by nlinarith only [ws,vc])
  rw [←ws] at prod budget
  have kp : 0<s^2 := sq_pos_of_pos (by linarith)
  have pos : 0<(1-tolerance)*s^2 := mul_pos (by norm_num [tolerance]) kp
  have wp : 0<w := by
    by_contra! h
    have e : w=0 := le_antisymm h wn
    rw [e] at prod
    nlinarith only [prod,low,mul_pos pos up]
  have dw : (1-tolerance)*s^2≤D*w := by
    apply le_of_mul_le_mul_right (a:=w) _ wp
    nlinarith only [low,prod,mul_le_mul_of_nonneg_left wu pos.le]
  dsimp only [tolerance] at dw budget low
  have dist : (D-w)^2≤(s/500000)^2 := by nlinarith only [dw,budget,kp]
  have d1 : D-w≤s/500000 := nonneg_le_nonneg_of_sq_le_sq (by positivity) (by nlinarith only [dist])
  have d2 : w-D≤s/500000 := by
    apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
    nlinarith only [dist]
  have sum1 : 1.999999*s≤D+w := by
    apply nonneg_le_nonneg_of_sq_le_sq (add_nonneg dn wn)
    nlinarith only [dw,sq_nonneg (D-w),kp]
  have sum2 : D+w≤2.000001*s := by
    apply nonneg_le_nonneg_of_sq_le_sq (by positivity)
    nlinarith only [budget,sq_nonneg (D-w),kp]
  have wl : 0.999998*s≤w := by linarith
  have wh : w≤1.000002*s := by linarith
  have dh : D≤1.000002*s := by linarith
  have ss : 0≤s := by linarith
  have squ := sq_le_sq' (by linarith : -(1.000002*s)≤w) wh
  have ph := mul_le_mul dh squ (sq_nonneg w) (by positivity : 0≤1.000002*s)
  have uh : u≤1.00001*s := by
    apply le_of_mul_le_mul_right (a:=s^2) _ kp
    nlinarith only [ph,prod,low,mul_nonneg ss (sq_nonneg s)]
  have a := sq_le_sq' (by linarith : -(1.00001*s)≤u) uh
  have b := sq_le_sq' (by linarith : -u≤0.999998*s) (wl.trans wu)
  have pay : 0.99997*u^2≤(1-1/10^12)*s^2 := by nlinarith only [a,kp]
  exact ⟨wl.trans wu,uh,by linarith,by nlinarith only [mul_le_mul_of_nonneg_right pay up.le,low],
    by nlinarith only [b,kp]⟩

/-- A deficit close to 2k forces at most one miss per 256 ordered residual pairs
and a symmetric target of size at most 17/16 times the residual. -/
theorem concentration {k g u M L h D V P F Y s : ℝ} (a : Data k g u M L h D V P F Y)
    (sp : 2048≤s) (sq : s^2=k) (up : 0<u)
    (low : (1-tolerance)*k*u≤P) (joint : D^2+V≤(2+tolerance)*k)
    (tail : g+u+2≤(2+tolerance)*k) :
    0.999998*s≤u ∧ u≤1.00001*s ∧ 256*F≤u^2 ∧ 16*Y≤17*u := by
  rw [←sq] at low joint tail
  obtain ⟨ul,uh,dh,pl,scale⟩ := counts_near sp up a.dn a.vn a.vc low a.product joint
  have large : 1024≤u := by linarith
  have z := mul_le_mul_of_nonneg_right dh (sub_nonneg.mpr a.fc)
  have few : 256*F≤u^2 := by
    apply le_of_mul_le_mul_right (a:=u) _ up
    nlinarith only [a.envelope,z,pl,mul_nonneg up.le (sq_nonneg u)]
  have cost : g+u+2≤2.003*u^2 := by
    dsimp only [tolerance] at tail
    nlinarith only [tail,scale,sq_nonneg u]
  refine ⟨ul,uh,few,?_⟩
  apply le_of_mul_le_mul_right (a:=u) _ up
  have lower : 0.98*u≤(63/64)*u-2 := by linarith
  nlinarith only [a.target,mul_le_mul_of_nonneg_right lower a.yn,cost,few,sq_nonneg u]

#print axioms concentration
end Green33OddResidual
