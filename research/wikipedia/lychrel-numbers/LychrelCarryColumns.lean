import Mathlib

/-! Carry restrictions for palindromic decimal sums (Estonian Olympiad 2023–24, F24). -/
namespace LychrelNumbers.NineRuns

/-- Column sums and incoming carries for an addition in base ten. -/
structure Columns (d : ℕ) where
  sum : ℕ → ℕ
  carry : ℕ → ℕ
  symmetric (i : ℕ) (hi : i < d) : sum (d - 1 - i) = sum i
  sum_le (i : ℕ) (hi : i < d) : sum i ≤ 18
  carry_zero : carry 0 = 0
  carry_le (i : ℕ) (hi : i ≤ d) : carry i ≤ 1
  next (i : ℕ) (hi : i < d) : carry (i + 1) = (sum i + carry i) / 10

def Columns.out {d : ℕ} (C : Columns d) (i : ℕ) : ℕ :=
  (C.sum i + C.carry i) % 10

private theorem mirror_next {d : ℕ} (C : Columns d) {i : ℕ} (hi : i < d) :
    C.carry (d-i) = (C.sum i + C.carry (d-1-i)) / 10 := by
  have h := C.next (d-1-i) (by omega)
  rw [C.symmetric i hi, show d-1-i+1 = d-i by omega] at h
  exact h

/-- If the result has its original length and is a palindrome, there is no carry. -/
theorem short_palindrome {d : ℕ} (C : Columns d) (he : C.carry d = 0)
    (hp : ∀ i < d, C.out i = C.out (d-1-i)) {i : ℕ} (hi : i < d) : C.sum i < 10 := by
  have sweep : ∀ j ≤ d, C.carry j = 0 ∧ C.carry (d-j) = 0 := by
    intro j
    induction j with
    | zero => simpa using And.intro C.carry_zero he
    | succ j ih =>
      intro hj
      have hj' : j < d := by omega
      obtain ⟨h1,h2⟩ := ih (by omega)
      have h := hp j hj'
      unfold Columns.out at h
      rw [C.symmetric j hj', h1] at h
      have h3 := C.carry_le (d-1-j) (by omega)
      have hc : C.carry (d-1-j) = 0 := by omega
      have hn := C.next j hj'
      have hm := mirror_next C hj'
      rw [h1] at hn
      rw [hc,h2] at hm
      exact ⟨by omega, by rwa [show d-(j+1) = d-1-j by omega]⟩
  obtain ⟨h, _⟩ := sweep i (by omega)
  have h' := (sweep (i+1) (by omega)).1
  have hn := C.next i hi
  omega

/-- If the final carry creates a new leading digit and the result is a palindrome,
each mirrored input pair sums to zero or eleven (Estonian Olympiad 2023–24, F24). -/
theorem long_palindrome {d : ℕ} (C : Columns d) (he : C.carry d = 1)
    (h0 : C.out 0 = 1) (hp : ∀ i, 0 < i → i < d → C.out i = C.out (d-i))
    {i : ℕ} (hi : i < d) : C.sum i = 0 ∨ C.sum i = 11 := by
  induction i with
  | zero =>
    have h := mirror_next C hi
    simp only [Nat.sub_zero, he] at h
    unfold Columns.out at h0
    rw [C.carry_zero, Nat.add_zero] at h0
    have hle := C.sum_le 0 hi
    have hc := C.carry_le (d-1) (by omega)
    omega
  | succ i ih =>
    have hi' : i < d := by omega
    have ha := C.next i hi'
    have hb := C.carry_le i (by omega)
    have hc := C.carry_le (d-(i+1)) (by omega)
    have hd := C.carry_le (d-1-(i+1)) (by omega)
    have hs := C.sum_le (i+1) hi
    have hm := mirror_next C hi
    have h := hp (i+1) (by omega) hi
    unfold Columns.out at h
    rw [show d-(i+1) = d-1-i by omega, C.symmetric i hi'] at h
    have heq : d-1-i = d-(i+1) := by omega
    rw [heq] at h
    have prev : C.carry i = 0 ∨ C.carry i = 1 := by omega
    have back : C.carry (d-(i+1)) = 0 ∨ C.carry (d-(i+1)) = 1 := by omega
    rcases ih hi' with hprev | hprev <;>
      rcases prev with hx | hx <;> rcases back with hy | hy <;>
      rw [hprev,hx] at ha <;> norm_num at ha <;>
      rw [ha,hprev,hy] at h <;> rw [hy] at hm <;> norm_num at h <;> omega

/-- Adjacent columns with two nines force a nine in the second output column. -/
theorem interior_nine {d : ℕ} (C : Columns d) {j : ℕ} (hj : j+1 < d)
    (h₀ : C.sum j = 18) (h₁ : C.sum (j+1) = 18) : C.out (j+1) = 9 := by
  have hn := C.next j (by omega)
  have hc := C.carry_le j (by omega)
  unfold Columns.out
  omega

end LychrelNumbers.NineRuns

#print axioms LychrelNumbers.NineRuns.short_palindrome
#print axioms LychrelNumbers.NineRuns.long_palindrome
#print axioms LychrelNumbers.NineRuns.interior_nine
