import FormalConjectures.Wikipedia.LychrelNumbers
import LychrelCarryColumns

/-! Decimal digits and carries for the original reverse-add operation. -/
namespace LychrelNumbers.NineRuns

def width (n : ℕ) := (Nat.digits 10 n).length
def digit (n i : ℕ) := n / 10^i % 10

private theorem digit_of_list (L : List ℕ) (h : ∀ a ∈ L, a < 10) (i : ℕ) :
    digit (Nat.ofDigits 10 L) i = L.getD i 0 := by
  induction L generalizing i with
  | nil => simp [digit, Nat.ofDigits]
  | cons a t ih =>
    have ha := h a List.mem_cons_self
    have ht : ∀ x ∈ t, x < 10 := fun _ hx => h _ (List.mem_cons_of_mem _ hx)
    cases i with
    | zero => simp [digit,Nat.ofDigits, Nat.mod_eq_of_lt ha]
    | succ i =>
      unfold digit
      rw [pow_succ',← Nat.div_div_eq_div_mul,Nat.ofDigits_div_eq_ofDigits_tail (by decide) _ h]
      exact ih ht i

theorem digit_reverse {n i : ℕ} (hi : i < width n) :
    digit (rev10 n) i = digit n (width n-1-i) := by
  let L := Nat.digits 10 n
  have small : ∀ a ∈ L.reverse, a < 10 := fun _ h =>
    Nat.digits_lt_base (by decide : 1<10) (List.mem_reverse.mp h)
  change digit (Nat.ofDigits 10 L.reverse) i = _
  rw [digit_of_list _ small]
  change _ = n / 10^(width n-1-i) % 10
  rw [← Nat.getD_digits _ _ (by decide : 2≤10)]
  change L.reverse.getD i 0 = L.getD (L.length-1-i) 0
  change i < L.length at hi
  have hr : i < L.reverse.length := by simpa using hi
  have hm : L.length-1-i < L.length := by omega
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hr,
    List.getElem?_eq_getElem hm,List.getElem_reverse]

def incoming (n m : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => (digit n i + digit m i + incoming n m i) / 10

private theorem incoming_le (n m i : ℕ) : incoming n m i ≤ 1 := by
  induction i with
  | zero => simp [incoming]
  | succ i ih =>
    have hn : digit n i < 10 := Nat.mod_lt _ (by decide)
    have hm : digit m i < 10 := Nat.mod_lt _ (by decide)
    rw [incoming]
    omega

theorem quotient_add (n m i : ℕ) :
    (n+m) / 10^i = n / 10^i + m / 10^i + incoming n m i := by
  induction i with
  | zero => simp [incoming]
  | succ i ih =>
    rw [pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,
      ← Nat.div_div_eq_div_mul,ih,incoming]
    unfold digit
    omega

def columns (n : ℕ) : Columns (width n) where
  sum i := digit n i + digit (rev10 n) i
  carry := incoming n (rev10 n)
  symmetric i hi := by
    rw [digit_reverse hi, digit_reverse (show width n - 1 - i < width n by omega),
      show width n - 1 - (width n - 1 - i) = i by omega]
    omega
  sum_le i _ := by
    have h : digit n i < 10 := Nat.mod_lt _ (by decide)
    have g : digit (rev10 n) i < 10 := Nat.mod_lt _ (by decide)
    omega
  carry_zero := rfl
  carry_le i _ := incoming_le _ _ i
  next _ _ := rfl

theorem output_digit (n i : ℕ) : (columns n).out i = digit (lychrelStep n) i := by
  change (digit n i+digit (rev10 n) i+incoming n (rev10 n) i)%10 =
    ((n+rev10 n)/10^i)%10
  rw [quotient_add]
  unfold digit
  omega

#print axioms LychrelNumbers.NineRuns.digit_reverse
#print axioms LychrelNumbers.NineRuns.quotient_add
#print axioms LychrelNumbers.NineRuns.output_digit
end LychrelNumbers.NineRuns
