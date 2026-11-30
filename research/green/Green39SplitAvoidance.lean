import Green39BinomialAvoidance

/-!
# Splitting a fixed-size avoidance probability

Conditioning on an initial part of a uniform sample factors the chance of missing a block.
Subtracting the worst overlap gives a damped sum of the two shorter-sample differences.
-/

open Real

namespace Green39SplitAvoidance

noncomputable def avoid (n k d : ℕ) : ℝ := ((n-d).choose k:ℝ)/n.choose k

theorem nonneg (n k d : ℕ) : 0≤avoid n k d := by unfold avoid; positivity

theorem anti (n k : ℕ) {d e : ℕ} (h : d≤e) : avoid n k e ≤ avoid n k d := by
  unfold avoid
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.choose_le_choose _ (by omega))) (by positivity)

theorem le_one (n k d : ℕ) : avoid n k d≤1 := by
  have h := anti n k (Nat.zero_le d)
  unfold avoid at h ⊢
  rw [Nat.sub_zero] at h
  by_cases z : n.choose k=0
  · simp [z]
  · simpa [z] using h

theorem decay {n k d : ℕ} (np : 0<n) (kn : k≤n) (dn : d≤n) :
    avoid n k d ≤ exp (-(d:ℝ)*k/n) := by
  simpa [avoid,Nat.cast_sub dn] using Green39BinomialAvoidance.avoid_exp (m:=n-d) np kn (Nat.sub_le n d)

theorem split {n k j : ℕ} (jk : j≤k) (kn : k≤n) (d : ℕ) :
    avoid n k d = avoid n j d*avoid (n-j) (k-j) d := by
  have top (u : ℕ) : (u.choose k:ℝ)*(k.choose j:ℝ)=(u.choose j:ℝ)*((u-j).choose (k-j):ℝ) := by
    exact_mod_cast Nat.choose_mul (n:=u) jk
  have a : 0<(n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos kn
  have b : 0<(n.choose j:ℝ) := by exact_mod_cast Nat.choose_pos (jk.trans kn)
  have c : 0<((n-j).choose (k-j):ℝ) := by exact_mod_cast Nat.choose_pos (show k-j≤n-j by omega)
  have sa := top (n-d)
  rw [show n-d-j=n-j-d by omega] at sa
  unfold avoid
  rw [div_mul_div_comm,div_eq_div_iff a.ne' (mul_pos b c).ne',←top n,←sa]
  ring

theorem damped {n k j d m L : ℕ} (jk : j≤k) (kn : k≤n) (part : j<n)
    (fit : m≤n-j) (small : d ≤ m) (far : L≤d) :
    avoid n k d-avoid n k m ≤
      exp (-(L:ℝ)*(k-j:ℕ)/(n-j:ℕ))*(avoid n j d-avoid n j m) +
      exp (-(L:ℝ)*j/n)*(avoid (n-j) (k-j) d-avoid (n-j) (k-j) m) := by
  have a : avoid n j m ≤ exp (-(L:ℝ)*j/n) :=
    (anti n j (far.trans small)).trans (decay (by omega) (jk.trans kn) (by omega))
  have b : avoid (n-j) (k-j) d ≤ exp (-(L:ℝ)*(k-j:ℕ)/(n-j:ℕ)) :=
    (anti (n-j) (k-j) far).trans (decay (by omega) (by omega) (by omega))
  have s1 := mul_le_mul_of_nonneg_right b (sub_nonneg.mpr (anti n j small))
  have s2 := mul_le_mul_of_nonneg_right a (sub_nonneg.mpr (anti (n-j) (k-j) small))
  rw [split jk kn d, split jk kn m]
  nlinarith only [s1,s2]

#print axioms split
#print axioms damped

end Green39SplitAvoidance
