import KeithDecimalRecurrence

/-! # A decimal prefix fixes a power-of-two residue of later Keith terms -/

namespace KeithNumber.DecimalCounts

private theorem delayed_divisibility (d r : ℕ) (D : ℕ → ℤ)
    (initial : ∀ j ≤ r, D j = 0)
    (delay : ∀ i, D (i+d+1) = 2*D (i+d)-D i) :
    ∀ k j : ℕ, j ≤ r → (2:ℤ)^(j+1) ∣ D (k*(d+1)+j) := by
  have step (k j : ℕ) : D ((k+1)*(d+1)+j) =
      2*D (k*(d+1)+j+d)-D (k*(d+1)+j) := by
    rw [show (k+1)*(d+1)+j = k*(d+1)+j+d+1 by ring,delay]
  intro k
  induction k with
  | zero =>
    intro j h
    simp [initial j h]
  | succ k prev =>
    intro j
    induction j with
    | zero =>
      intro _
      rw [step]
      simpa only [zero_add,pow_one] using
        dvd_sub (dvd_mul_right (2:ℤ) (D (k*(d+1)+0+d))) (by simpa using prev 0 (Nat.zero_le r))
    | succ j ih =>
      intro jr
      have low := ih (by omega)
      have high := prev (j+1) jr
      rw [step,show k*(d+1)+(j+1)+d = (k+1)*(d+1)+j by ring]
      apply dvd_sub _ high
      rw [pow_succ']
      exact mul_dvd_mul_left _ low

theorem prefix_congruence {w v : List ℕ} {d r : ℕ}
    (hw : w.length=d) (hv : v.length=d) (rd : r < d)
    (same : ∀ j ≤ r, w.getD j 0=v.getD j 0) (k : ℕ) :
    (2:ℤ)^(r+1) ∣ (term w (k*(d+1)+r):ℤ)-term v (k*(d+1)+r) := by
  have wn : w ≠ [] := by intro z; simp [z] at hw; omega
  have vn : v ≠ [] := by intro z; simp [z] at hv; omega
  let D (i : ℕ) := (term w i:ℤ)-term v i
  have initial (j : ℕ) (h : j≤r) : D j=0 := by
    dsimp only [D]
    rw [seed w (j:=j) (by omega),seed v (j:=j) (by omega),same j h,sub_self]
  have delay (i : ℕ) : D (i+d+1)=2*D (i+d)-D i := by
    have x := delayed w wn i
    have y := delayed v vn i
    rw [hw] at x
    rw [hv] at y
    have X : (term w (i+d+1):ℤ)+term w i=2*term w (i+d) := by exact_mod_cast x
    have Y : (term v (i+d+1):ℤ)+term v i=2*term v (i+d) := by exact_mod_cast y
    dsimp only [D]
    linarith
  exact delayed_divisibility d r D initial delay k r le_rfl

end KeithNumber.DecimalCounts

#print axioms KeithNumber.DecimalCounts.prefix_congruence
