import Green95PalindromicDigitPairs
import Green95CarryPathConstraints

/-! Encoding and decoding fixed-carry sums of literal consecutive-length palindromes. -/

open Green95IntegerColumnCarries Green95CanonicalPalindromeDigits Green95PalindromicDigitPairs
open Green95MirrorPathColumns Green95CarryPathBudgets Green95CarryPathConstraints
open Green95CarryWordEnumeration

namespace Green95ConsecutivePalindromes

def mask (g a b i : ℕ) : Bool := decide (carry g a b (i+1) ≠ 0)

def Realizes (g n : ℕ) (c : ℕ → Bool) (a b : ℕ) :=
  Valid g n a b ∧ ∀ i < n, mask g a b i = c i

theorem bounded_digit_ext {g n a b : ℕ} (hg : 1 < g) (ha : (g.digits a).length = n)
    (hb : (g.digits b).length = n) (h : ∀ i < n, digit g a i = digit g b i) : a = b := by
  apply (Nat.digits_inj_iff (b := g)).mp
  apply List.ext_getElem
  · omega
  · intro i hi hj
    have he := h i (by omega)
    rwa [read_digits hg, read_digits hg, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] at he

theorem recover {g n a b : ℕ} (hg : 1 < g) (h : Valid g n a b) :
    longValue g n (extract g a b) = a ∧ shortValue g n (extract g a b) = b := by
  have long : vector n (fun i => extract g a b (longIndex n i)) = g.digits a := by
    apply List.ext_getElem
    · simpa [vector] using h.2.2.1.symm
    · intro i hi hj
      have hin : i < n := by simpa [vector] using hi
      simp [vector, extract_long hg h hin, read_digits hg, List.getElem?_eq_getElem hj]
  have short : vector (n-1) (fun i => extract g a b (shortIndex n i)) = g.digits b := by
    apply List.ext_getElem
    · simpa [vector] using h.2.2.2.symm
    · intro i hi hj
      have hin : i < n-1 := by simpa [vector] using hi
      simp [vector, extract_short hg h hin, read_digits hg, List.getElem?_eq_getElem hj]
  simp [longValue, shortValue, long, short, Nat.ofDigits_digits]

theorem next_eq {g a b x y i : ℕ} (he : mask g a b i = mask g x y i) :
    carry g a b (i+1) = carry g x y (i+1) := by
  have h₁ := carry_le_one g a b (i+1)
  have h₂ := carry_le_one g x y (i+1)
  simp [mask] at he
  omega

theorem digit_sums {g n a b x y : ℕ} {c : ℕ → Bool} (h : Realizes g n c a b)
    (k : Realizes g n c x y) (hs : a+b = x+y) {i : ℕ} (hi : i < n) :
    digit g a i + digit g b i = digit g x i + digit g y i := by
  apply raw_sum_eq hs _ (next_eq ((h.2 i hi).trans (k.2 i hi).symm))
  cases i with
  | zero => simp [carry_zero]
  | succ i => exact next_eq ((h.2 i (by omega)).trans (k.2 i (by omega)).symm)

theorem word_injective {g n a b x y : ℕ} (hg : 1 < g) (hn : 2 ≤ n) {c : ℕ → Bool}
    (h : Realizes g n c a b) (k : Realizes g n c x y) (hs : a+b = x+y) :
    ∀ i < n, extract g a b i = extract g x y i := by
  apply path_unique
  · have ht := digit_sums h k hs (by omega : n-1 < n)
    rw [(top hg hn h.1).1, (top hg hn h.1).2, (top hg hn k.1).1, (top hg hn k.1).2] at ht
    exact Nat.add_right_cancel ht
  · intro i hi
    simpa [extract_long hg h.1 (by omega : i < n), extract_long hg k.1 (by omega : i < n),
      extract_short hg h.1 (by omega : i < n-1), extract_short hg k.1 (by omega : i < n-1)]
      using digit_sums h k hs (by omega : i < n)

theorem unique_pair {g n a b x y : ℕ} (hg : 1 < g) (hn : 2 ≤ n) {c : ℕ → Bool}
    (h : Realizes g n c a b) (k : Realizes g n c x y) (hs : a+b = x+y) : a=x ∧ b=y := by
  have he := word_injective hg hn h k hs
  constructor
  · apply bounded_digit_ext hg h.1.2.2.1 k.1.2.2.1
    intro i hi
    simpa [extract_long hg h.1 hi, extract_long hg k.1 hi] using he _ (long_lt hi)
  · apply bounded_digit_ext hg h.1.2.2.2 k.1.2.2.2
    intro i hi
    simpa [extract_short hg h.1 hi, extract_short hg k.1 hi] using he _ (short_lt (by omega : i+1 < n))

theorem raw_constraint {g a b i : ℕ} (hg : 1 < g) :
    reflect g (mask g a b i) (digit g a i) +
      reflect g (mask g a b i) (digit g b i) < g := by
  have hd (x : ℕ) : digit g x i < g := Nat.mod_lt _ (by omega)
  have h₀ := carry_le_one g a b i
  have h₁ := carry_le_one g a b (i+1)
  have he := addition g a b i
  by_cases hc : carry g a b (i+1) = 0
  · simp [mask, hc, reflect]
    rw [hc, Nat.mul_zero, Nat.add_zero] at he
    have := hd (a+b)
    omega
  · have he' : carry g a b (i+1) = 1 := by omega
    rw [he', Nat.mul_one] at he
    simp [mask, hc, reflect]
    have := hd a
    have := hd b
    omega

end Green95ConsecutivePalindromes
