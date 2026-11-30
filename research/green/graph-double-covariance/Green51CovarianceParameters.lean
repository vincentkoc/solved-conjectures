import Green51UniformMomentSum

/-! # Three avoidance probabilities and the normalized variance identity -/

open scoped Pointwise

namespace Green51GraphDoubleCovariance

noncomputable def one_miss (q : ℝ) (r : ℕ) := ((q-1)/q)^(2*r)
noncomputable def same_miss (q : ℝ) (r : ℕ) := ((q-2)/q)^(2*r)
noncomputable def cross_miss (q : ℝ) (r : ℕ) := (((q-1)^4+(q-1))/q^4)^r

noncomputable def normalized_variance (s q p v u : ℝ) :=
  (s-1)*q/s^2*(p*(1-p)+(q-1)*(v-p^2))+(s-1)*(s-2)/s^2*(q^2*(u-p^2))

theorem normal_form {s q W p v u d B c : ℝ} (hs : s≠0) (hq : q≠0) (hw : W≠0)
    (dh : d=W*(q*(p+(q-1)*v))) (bh : B=W*u) (ch : c=(s-1)*q*p) :
    q^2*(((s-1)*(d+(s-2)*q^2*B)-W*c^2)/((s*q)^2*W))=normalized_variance s q p v u := by
  rw [dh,bh,ch,normalized_variance]
  field_simp
  <;> ring

theorem power_cancel (q z : ℝ) (n : ℕ) (hq : q≠0) : q^n*(z/q)^n=z^n := by
  rw [←mul_pow,show q*(z/q)=z by field_simp]

end Green51GraphDoubleCovariance

#print axioms Green51GraphDoubleCovariance.one_miss
#print axioms Green51GraphDoubleCovariance.same_miss
#print axioms Green51GraphDoubleCovariance.cross_miss
#print axioms Green51GraphDoubleCovariance.normalized_variance
#print axioms Green51GraphDoubleCovariance.normal_form
#print axioms Green51GraphDoubleCovariance.power_cancel
