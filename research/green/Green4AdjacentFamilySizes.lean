import Green4CraneFamilyThreshold

/-! # The factorial recurrence and its integer crossing. -/

namespace Green4AdjacentFamilySizes

/-- The symmetric-group count, twice the alternating-group count for n ≥ 5. -/
def weight (n k : ℕ) := k * (n-k).descFactorial k * (n-1-k).factorial

theorem factorial_identity {n k : ℕ} (h : 2*k ≤ n) :
    weight n k * (n-2*k).factorial = k * (n-k).factorial * (n-1-k).factorial := by
  have he := Nat.factorial_mul_descFactorial (show k ≤ n-k by omega)
  rw [show n-k-k = n-2*k by omega] at he
  unfold weight
  rw [← he]
  ac_rfl

theorem recurrence {n k : ℕ} (h : 2*k+2 ≤ n) :
    weight n (k+1) * (k*(n-k)*(n-k-1)) =
      weight n k * ((k+1)*(n-2*k)*(n-2*k-1)) := by
  have h1 := factorial_identity (n := n) (k := k+1) (by omega)
  have h0 := factorial_identity (n := n) (k := k) (by omega)
  have hf (a : ℕ) (ha : 1 ≤ a) : a.factorial = a*(a-1).factorial := by
    cases a with
    | zero => omega
    | succ a => simp [Nat.factorial_succ]
  have ha := hf (n-2*k) (by omega)
  have hb := hf (n-2*k-1) (by omega)
  have hc := hf (n-k) (by omega)
  have hd := hf (n-k-1) (by omega)
  rw [hb] at ha
  rw [show n-2*k-1-1 = n-2*(k+1) by omega] at ha
  rw [show n-(k+1) = n-k-1 by omega, show n-1-(k+1) = n-k-1-1 by omega] at h1
  rw [show n-1-k = n-k-1 by omega, hc] at h0
  apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos (n-2*(k+1)))
  calc
    _ = (weight n (k+1) * (n-2*(k+1)).factorial) * (k*(n-k)*(n-k-1)) := by ac_rfl
    _ = k * ((n-k)*(n-k-1).factorial) * (n-k-1).factorial * (k+1) := by
      rw [h1]
      conv_rhs => arg 1; arg 2; rw [hd]
      ac_rfl
    _ = (weight n k * (n-2*k).factorial) * (k+1) := by rw [h0]
    _ = _ := by rw [ha]; ac_rfl

theorem weight_pos {n k : ℕ} (hk : 0 < k) (h : 2*k ≤ n) : 0 < weight n k := by
  have eq := factorial_identity h
  by_contra! hz
  have hz' : weight n k = 0 := by omega
  rw [hz', zero_mul] at eq
  have hp : 0 < k * (n-k).factorial * (n-1-k).factorial :=
    Nat.mul_pos (Nat.mul_pos hk (Nat.factorial_pos _)) (Nat.factorial_pos _)
  omega

theorem compare_next {n k : ℕ} (hn : 6 ≤ n) (hk : 1 ≤ k) (h : 2*k+2 ≤ n) :
    (weight n k < weight n (k+1) ↔ 4*k^2+5*k < 2*n) ∧
      (weight n (k+1) < weight n k ↔ 2*n ≤ 4*k^2+5*k) := by
  let L := k*(n-k)*(n-k-1)
  let R := (k+1)*(n-2*k)*(n-2*k-1)
  have hL : 0 < L := Nat.mul_pos (Nat.mul_pos hk (by omega)) (by omega)
  have hw : 0 < weight n k := weight_pos hk (by omega)
  have hrec : weight n (k+1) * L = weight n k * R := recurrence h
  have he : (R : ℤ) - L = Green4CraneFamilyThreshold.difference n k := by
    dsimp [L,R,Green4CraneFamilyThreshold.difference]
    push_cast [Nat.cast_sub (show k ≤ n by omega), Nat.cast_sub (show 2*k ≤ n by omega),
      Nat.cast_sub (show 1 ≤ n-k by omega), Nat.cast_sub (show 1 ≤ n-2*k by omega)]
    ring
  constructor
  · calc
      _ ↔ weight n k * L < weight n (k+1) * L := (Nat.mul_lt_mul_right hL).symm
      _ ↔ L < R := by rw [hrec, Nat.mul_lt_mul_left hw]
      _ ↔ 0 < Green4CraneFamilyThreshold.difference n k := by rw [← he]; omega
      _ ↔ _ := by
        rw [Green4CraneFamilyThreshold.step_pos_iff (by exact_mod_cast hn)
          (by exact_mod_cast hk) (by exact_mod_cast h)]
        exact_mod_cast Iff.rfl
  · calc
      _ ↔ weight n (k+1) * L < weight n k * L := (Nat.mul_lt_mul_right hL).symm
      _ ↔ R < L := by rw [hrec, Nat.mul_lt_mul_left hw]
      _ ↔ Green4CraneFamilyThreshold.difference n k < 0 := by rw [← he]; omega
      _ ↔ _ := by
        constructor
        · intro hd
          by_contra! hg
          have hh := Green4CraneFamilyThreshold.positive_of_above
            (k := (k : ℤ)) (n := (n : ℤ)) (by exact_mod_cast hk)
            (by exact_mod_cast hn) (by exact_mod_cast hg)
          omega
        · exact fun hg => Green4CraneFamilyThreshold.negative_of_below
            (by exact_mod_cast hk) (by exact_mod_cast h) (by exact_mod_cast hg)

end Green4AdjacentFamilySizes

#print axioms Green4AdjacentFamilySizes.weight
#print axioms Green4AdjacentFamilySizes.factorial_identity
#print axioms Green4AdjacentFamilySizes.recurrence
#print axioms Green4AdjacentFamilySizes.weight_pos
#print axioms Green4AdjacentFamilySizes.compare_next
