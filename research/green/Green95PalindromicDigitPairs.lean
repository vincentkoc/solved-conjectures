import Green95CanonicalPalindromeDigits
import Green95MirrorPathColumns

/-! Canonical base digits for a pair of positive palindromes with consecutive lengths. -/

open Green95CanonicalPalindromeDigits Green95IntegerColumnCarries Green95MirrorPathColumns

namespace Green95PalindromicDigitPairs

def longValue (g n : ℕ) (w : ℕ → ℕ) :=
  Nat.ofDigits g (vector n (fun i => w (longIndex n i)))

def shortValue (g n : ℕ) (w : ℕ → ℕ) :=
  Nat.ofDigits g (vector (n-1) (fun i => w (shortIndex n i)))

def Valid (g n : ℕ) (a b : ℕ) :=
  Green95.IsPalindrome g a ∧ Green95.IsPalindrome g b ∧
    (g.digits a).length = n ∧ (g.digits b).length = n-1

theorem valid_values {g n : ℕ} (hg : 1 < g) (hn : 2 ≤ n) {w : ℕ → ℕ}
    (hw : ∀ i < n, w i < g) (h₀ : w 0 ≠ 0) (h₁ : w 1 ≠ 0) :
    Valid g n (longValue g n w) (shortValue g n w) := by
  have hL := canonical hg (show 0 < n by omega) (w := fun i => w (longIndex n i))
    (fun i hi => hw _ (long_lt hi)) (by simpa [longIndex] using h₀)
    (fun i hi => congrArg w (long_mirror hi))
  have hS := canonical hg (show 0 < n-1 by omega) (w := fun i => w (shortIndex n i))
    (fun i hi => hw _ (short_lt (by omega))) (by simpa [shortIndex] using h₁)
    (fun i hi => by rw [show n-1-1 = n-2 by omega, short_mirror (by omega : i+1<n)])
  refine ⟨hL.2, hS.2, ?_, ?_⟩
  · rw [longValue, hL.1]
    simp [vector]
  · rw [shortValue, hS.1]
    simp [vector]

theorem read_long {g n : ℕ} (hg : 1 < g) {w : ℕ → ℕ}
    (hw : ∀ i < n, w i < g) (i : ℕ) :
    digit g (longValue g n w) i = if i < n then w (longIndex n i) else 0 :=
  read_vector hg (fun _ hj => hw _ (long_lt hj)) i

theorem read_short {g n : ℕ} (hg : 1 < g) {w : ℕ → ℕ}
    (hw : ∀ i < n, w i < g) (i : ℕ) :
    digit g (shortValue g n w) i = if i < n-1 then w (shortIndex n i) else 0 :=
  read_vector hg (fun j hj => hw _ (short_lt (by omega))) i

def extract (g a b j : ℕ) := if j % 2 = 0 then digit g a (j/2) else digit g b (j/2)

theorem extract_lt {g : ℕ} (hg : 0 < g) (a b j : ℕ) : extract g a b j < g := by
  simp only [extract, digit]
  split <;> exact Nat.mod_lt _ hg

theorem extract_long {g n a b : ℕ} (hg : 1 < g) (h : Valid g n a b) {i : ℕ} (hi : i < n) :
    extract g a b (longIndex n i) = digit g a i := by
  simp [extract, longIndex]
  rcases le_total i (n-1-i) with he|he
  · rw [min_eq_left he]
  · rw [min_eq_right he, mirror hg h.1 h.2.2.1 hi]

theorem extract_short {g n a b : ℕ} (hg : 1 < g) (h : Valid g n a b) {i : ℕ} (hi : i < n-1) :
    extract g a b (shortIndex n i) = digit g b i := by
  simp [extract, shortIndex]
  rw [show (2*min i (n-2-i)+1)/2 = min i (n-2-i) by omega]
  rcases le_total i (n-2-i) with he|he
  · rw [min_eq_left he]
  · rw [min_eq_right he, ← show n-1-1 = n-2 by omega, mirror hg h.2.1 h.2.2.2 hi]

theorem top {g n a b : ℕ} (hg : 1 < g) (hn : 2 ≤ n) (h : Valid g n a b) :
    digit g a (n-1) = extract g a b 0 ∧ digit g b (n-1) = 0 := by
  constructor
  · simpa [extract] using (mirror hg h.1 h.2.2.1 (by omega : 0 < n))
  · rw [read_digits hg]
    simp [List.getElem?_eq_none (by rw [h.2.2.2] : (g.digits b).length ≤ n-1)]

end Green95PalindromicDigitPairs
