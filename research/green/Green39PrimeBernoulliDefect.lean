import Green39BernoulliOverlapTransform

/-! # Joint Bernoulli vacancy excess on an arbitrary prime test block -/

open Finset Green39TemplateLossProfile Green39BernoulliOverlapTransform
open scoped Pointwise

namespace Green39PrimeBernoulliDefect

theorem excess {p : ℕ} [NeZero p] (hp : p.Prime) (T : Finset (ZMod p)) (fit : 2*T.card≤p)
    {s q : ℝ} (sp : 0<s) (qp : 0<q) (sq : s+q=1) :
    ∑ z : ZMod p, (q^(defect T z)-q^T.card) ≤ (1-q^T.card)*(1+2*q/s) := by
  let u := s/q
  have up : 0<u := div_pos sp qp
  have one : 1+u=q⁻¹ := by dsimp [u];field_simp;linarith
  have ident (z : ZMod p) : q^T.card*((1+u)^(T.addConvolution (-T) z)-1) =
      q^(defect T z)-q^T.card := by
    have dim : defect T z+T.addConvolution (-T) z=T.card :=
      Nat.sub_add_cancel Finset.addConvolution_le_card_left
    rw [mul_sub,one,inv_pow,mul_one,←dim,pow_add]
    field_simp
  have total : q^T.card*((1+u)^T.card-1)=1-q^T.card := by
    rw [one,mul_sub,inv_pow,mul_inv_cancel₀ (pow_ne_zero _ qp.ne'),mul_one]
  have fac : 2/u=2*q/s := by dsimp [u];field_simp
  have bound := mul_le_mul_of_nonneg_left (transform hp T fit up) (pow_nonneg qp.le T.card)
  rw [mul_sum,←mul_assoc,total,fac] at bound
  simpa only [ident] using bound

theorem row {p : ℕ} [NeZero p] (hp : p.Prime) (T B : Finset (ZMod p)) (fit : 2*T.card≤p)
    (x : ZMod p) {s q : ℝ} (sp : 0<s) (qp : 0<q) (sq : s+q=1) :
    (∑ y∈B,q^(defect T (-x+y))) ≤ (B.card:ℝ)*q^T.card+(1-q^T.card)*(1+2*q/s) := by
  let f := fun z => q^(defect T z)-q^T.card
  have pos (z : ZMod p) : 0≤f z := sub_nonneg.mpr
    (pow_le_pow_of_le_one qp.le (by linarith only [sq,sp]) (defect_le T z))
  have all := sum_le_sum_of_subset_of_nonneg (subset_univ (B.image fun y => -x+y)) (fun z _ _ => pos z)
  rw [sum_image (add_right_injective (-x)).injOn] at all
  have bound := all.trans (excess hp T fit sp qp sq)
  dsimp [f] at bound
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul] at bound
  linarith only [bound]

#print axioms excess
#print axioms row

end Green39PrimeBernoulliDefect
