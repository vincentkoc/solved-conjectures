import Mathlib

/-! # Short modular line segments lie on one integer line -/

namespace Green32ModularShortLines

abbrev Point := ℤ × ℤ

def onLine (p : ℕ) (r t : ZMod p) (u : Point) : Prop :=
  (u.2 : ZMod p) = t + r * (u.1 : ZMod p)

def det (u v w : Point) : ℤ :=
  (v.1-u.1)*(w.2-u.2)-(v.2-u.2)*(w.1-u.1)

theorem det_mod {p : ℕ} {r t : ZMod p} {u v w : Point}
    (hu : onLine p r t u) (hv : onLine p r t v) (hw : onLine p r t w) :
    (det u v w : ZMod p)=0 := by
  unfold onLine at hu hv hw
  simp only [det, Int.cast_sub, Int.cast_mul, hu, hv, hw]
  ring

theorem in_box {p s : ℕ} {r t : ZMod p} {u v w : Point}
    (hu : onLine p r t u) (hv : onLine p r t v) (hw : onLine p r t w)
    (vx : |v.1-u.1| ≤ s) (vy : |v.2-u.2| ≤ s) (wx : |w.1-u.1| ≤ s) (wy : |w.2-u.2| ≤ s)
    (small : 2*s^2<p) : det u v w=0 := by
  have h := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (det_mod hu hv hw)
  have h₁ := mul_le_mul vx wy (abs_nonneg _) (Nat.cast_nonneg s : (0:ℤ) ≤ s)
  have h₂ := mul_le_mul vy wx (abs_nonneg _) (Nat.cast_nonneg s : (0:ℤ) ≤ s)
  have bound : |det u v w| ≤ 2*(s:ℤ)^2 := by
    calc
      |det u v w| ≤ |(v.1-u.1)*(w.2-u.2)|+|(v.2-u.2)*(w.1-u.1)| := by
        simpa only [det,sub_zero,zero_sub,abs_neg] using
          (abs_sub_le ((v.1-u.1)*(w.2-u.2)) 0 ((v.2-u.2)*(w.1-u.1)))
      _ ≤ 2*(s:ℤ)^2 := by rw [abs_mul,abs_mul]; nlinarith
  have lt : |det u v w| < (p:ℤ) := bound.trans_lt (by exact_mod_cast small)
  by_contra ne
  have dvdabs : (p:ℤ) ∣ |det u v w| := (dvd_abs ..).mpr h
  exact (not_le_of_gt lt) (Int.le_of_dvd (abs_pos.mpr ne) dvdabs)

theorem dominant {a b x y : ℤ} (nz : a≠0) (dir : |b| ≤ |a|) (col : a*y=b*x) :
    |y| ≤ |x| := by
  have eq := congrArg abs col
  rw [abs_mul, abs_mul] at eq
  have bound := mul_le_mul_of_nonneg_right dir (abs_nonneg x)
  exact (le_of_mul_le_mul_left (eq.trans_le bound) (abs_pos.mpr nz))

end Green32ModularShortLines

#print axioms Green32ModularShortLines.in_box
#print axioms Green32ModularShortLines.dominant
