import FormalConjectures.Wikipedia.ErdosMoser

/-! # Base multiplicities from a common second-order approximation -/

namespace ErdosMoser.DyadicCounts

theorem original_type : (type_of% ErdosMoser.erdos_moser_conjecture) ↔
    ∀ k m : ℕ, 0 < k → 0 < m → powerSum k m = m^k → k=1 ∧ m=3 := Iff.rfl

theorem shared_slope_width {s t w C D : ℝ} (sp : 0 < s) (st : s ≤ t)
    (cp : 0 < C) (large : 2*D ≤ C*s)
    (ha : |w*s^2-C| * s ≤ D) (hb : |w*t^2-C| * t ≤ D) :
    C*(t-s) ≤ 2*D := by
  have h := (mul_le_mul_of_nonneg_left st (abs_nonneg (w*t^2-C))).trans hb
  have lo := (mul_le_mul_of_nonneg_right (neg_le_abs (w*s^2-C)) sp.le).trans ha
  have hi := (mul_le_mul_of_nonneg_right (le_abs_self (w*t^2-C)) sp.le).trans h
  have strong : C ≤ 2*w*s^2 := by
    apply le_of_mul_le_mul_right (a:=s) _ sp
    linarith only [lo,large]
  have wp : 0 ≤ w := by
    by_contra! hn
    have := mul_neg_of_neg_of_pos hn (sq_pos_of_pos sp)
    linarith only [strong,cp,this]
  have gap : 2*s*(t-s) ≤ t^2-s^2 := by nlinarith only [sq_nonneg (t-s)]
  calc
    _ ≤ (2*w*s^2)*(t-s) := mul_le_mul_of_nonneg_right strong (sub_nonneg.mpr st)
    _ = (w*s)*(2*s*(t-s)) := by ring
    _ ≤ (w*s)*(t^2-s^2) := mul_le_mul_of_nonneg_left gap (by positivity)
    _ ≤ 2*D := by linarith only [lo,hi]

end ErdosMoser.DyadicCounts

#print axioms ErdosMoser.DyadicCounts.original_type
#print axioms ErdosMoser.DyadicCounts.shared_slope_width
