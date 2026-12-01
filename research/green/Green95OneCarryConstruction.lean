import Green95ConsecutivePalindromes

/-! Four fixed path digits realize the same one-carry vector in every base, including base two. -/

open Green95IntegerColumnCarries Green95PalindromicDigitPairs Green95MirrorPathColumns
open Green95ConsecutivePalindromes

namespace Green95OneCarryConstruction

def extend (g : ℕ) (v : ℕ → ℕ) (i : ℕ) :=
  if i < 2 then g-1 else if i < 4 then 0 else v (i-4)

def singleCarry (i : ℕ) : Bool := decide (i=0)

theorem extend_lt {g m : ℕ} (hg : 1 < g) {v : ℕ → ℕ} (hv : ∀ i < m, v i < g)
    {i : ℕ} (hi : i < m+4) : extend g v i < g := by
  unfold extend
  split_ifs <;> first | omega | exact hv _ (by omega)

theorem edge_low {g m : ℕ} (hg : 1 < g) {v : ℕ → ℕ} (hv : ∀ i < m, v i < g)
    (he : ∀ i, i+1 < m → v i + v (i+1) < g) {j : ℕ} (hj : j+1 < m+4) (hne : j ≠ 0) :
    extend g v j + extend g v (j+1) < g := by
  by_cases h : j < 4
  · interval_cases j <;> simp_all [extend] <;> omega
  · have h₁ := he (j-4) (by omega)
    simpa [extend, show ¬j<2 by omega, h, show ¬j+1<2 by omega,
      show ¬j+1<4 by omega, show j+1-4=j-4+1 by omega] using h₁

theorem column_data {g m : ℕ} (hg : 1 < g) (hm : 0 < m) {v : ℕ → ℕ}
    (hv : ∀ i < m, v i < g) (he : ∀ i, i+1 < m → v i + v (i+1) < g) :
    let w := extend g v
    let a := longValue g (m+4) w
    let b := shortValue g (m+4) w
    digit g a 0 + digit g b 0 = 2*(g-1) ∧
    digit g a 1 + digit g b 1 = 0 ∧
    ∀ i, 0 < i → i < m+4 → digit g a i + digit g b i < g := by
  dsimp only
  have hw := fun i (hi : i < m+4) => extend_lt hg hv hi
  constructor
  · simp [read_long hg hw, read_short hg hw, longIndex, shortIndex, extend, two_mul]
  constructor
  · simp [read_long hg hw, read_short hg hw, longIndex, shortIndex, extend]
  · intro i hip hin
    by_cases ht : i = m+4-1
    · subst i
      rw [read_long hg hw, read_short hg hw, if_pos hin, if_neg (by omega), Nat.add_zero]
      exact hw _ (long_lt hin)
    · obtain ⟨j, hj, hc⟩ := column_covered (by omega : i+1 < m+4)
      rw [read_long hg hw, read_short hg hw, if_pos hin, if_pos (by omega), ← hc, index_edge hj]
      apply edge_low hg hv he hj
      rintro rfl
      simp [column] at hc
      omega

theorem realize {g m : ℕ} (hg : 1 < g) (hm : 0 < m) {v : ℕ → ℕ}
    (hv : ∀ i < m, v i < g) (he : ∀ i, i+1 < m → v i + v (i+1) < g) :
    Realizes g (m+4) singleCarry (longValue g (m+4) (extend g v))
      (shortValue g (m+4) (extend g v)) := by
  let a := longValue g (m+4) (extend g v)
  let b := shortValue g (m+4) (extend g v)
  obtain ⟨hz,ho,hb⟩ := column_data hg hm hv he
  change digit g a 0 + digit g b 0 = _ at hz
  change digit g a 1 + digit g b 1 = _ at ho
  change ∀ i, 0 < i → i < m+4 → digit g a i + digit g b i < g at hb
  have hh (i : ℕ) (hi : i ≤ m+4) : carry g a b i = if i=1 then 1 else 0 := by
    induction i with
    | zero => simp [carry_zero]
    | succ i ih =>
      rw [next_carry (by omega : 0<g), ih (by omega)]
      rcases i with _|(_|i)
      · simp only [hz, Nat.zero_ne_one, if_false, Nat.add_zero, Nat.reduceAdd, if_true]
        apply Nat.div_eq_of_lt_le <;> omega
      · simp [ho, Nat.div_eq_of_lt hg]
      · simpa using Nat.div_eq_of_lt (hb (i+2) (by omega) (by omega))
  constructor
  · exact valid_values hg (by omega) (fun _ hi => extend_lt hg hv hi)
      (by simp [extend]; omega) (by simp [extend]; omega)
  · intro i hi
    change decide (carry g a b (i+1) ≠ 0) = _
    rw [hh _ (by omega)]
    by_cases h : i=0 <;> simp [singleCarry, h]

end Green95OneCarryConstruction
