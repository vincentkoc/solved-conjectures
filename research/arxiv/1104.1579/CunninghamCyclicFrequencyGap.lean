import CunninghamCyclicSieveSpectrum

/-! Separation of cyclic frequencies whose orders divide bounded positive periods. -/

namespace CunninghamChain.CyclicSieve

open Finset ZMod

private lemma ordered_gap {M Y a b d e : ℕ} (hM : 0 < M) (lt : a < b)
    (dp : 0 < d) (ep : 0 < e) (ds : d ≤ Y) (es : e ≤ Y)
    (da : M ∣ a*d) (eb : M ∣ b*e) :
    1 ≤ (Y^2:ℕ) * |(a:ℝ)/M - (b:ℝ)/M| := by
  have dvd : M ∣ (b-a)*(d*e) := by
    rw [Nat.sub_mul]
    apply Nat.dvd_sub
    · simpa [mul_assoc,mul_comm,mul_left_comm] using dvd_mul_of_dvd_left eb d
    · simpa [mul_assoc] using dvd_mul_of_dvd_left da e
  have lower := Nat.le_of_dvd (Nat.mul_pos (Nat.sub_pos_of_lt lt) (Nat.mul_pos dp ep)) dvd
  have cap : d*e ≤ Y^2 := by simpa [sq] using Nat.mul_le_mul ds es
  have bound := lower.trans (Nat.mul_le_mul_left (b-a) cap)
  have real : (M:ℝ) ≤ ((b:ℝ)-a)*(Y^2:ℕ) := by
    rw [← Nat.cast_sub lt.le]
    exact_mod_cast bound
  have pos : 0 < (M:ℝ) := by exact_mod_cast hM
  rw [← sub_div,abs_div,abs_of_pos pos,abs_of_nonpos (by exact_mod_cast (show (a:ℤ)-b≤0 by omega)),
    ← mul_div_assoc,le_div_iff₀ pos,one_mul]
  linarith only [real]

/-- The full period may be very large; separation uses only a bound for the component periods. -/
theorem bounded_period_gap {M Y : ℕ} [NeZero M] {h j : ZMod M} (ne : h ≠ j)
    {d e : ℕ} (dp : 0<d) (ep : 0<e) (ds : d≤Y) (es : e≤Y)
    (hd : M ∣ h.val*d) (je : M ∣ j.val*e) :
    1 ≤ (Y^2:ℕ) * |(h.val:ℝ)/M - (j.val:ℝ)/M| := by
  have hn : h.val ≠ j.val := fun eq => ne (ZMod.val_injective M eq)
  rcases lt_or_gt_of_ne hn with lt | lt
  · exact ordered_gap (NeZero.pos M) lt dp ep ds es hd je
  · rw [abs_sub_comm]
    exact ordered_gap (NeZero.pos M) lt ep dp es ds je hd

end CunninghamChain.CyclicSieve

#print axioms CunninghamChain.CyclicSieve.bounded_period_gap
