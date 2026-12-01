import FormalConjectures.GreensOpenProblems.«95»
import Green95IntegerColumnCarries

/-! Base digits, their mirrors, and their reconstruction for the canonical palindrome predicate. -/

open Green95IntegerColumnCarries

namespace Green95CanonicalPalindromeDigits

def vector (n : ℕ) (w : ℕ → ℕ) := List.ofFn (fun i : Fin n => w i)

theorem read_list {g : ℕ} (hg : 1 < g) (L : List ℕ) (h : ∀ x ∈ L, x < g) (i : ℕ) :
    digit g (Nat.ofDigits g L) i = L[i]?.getD 0 := by
  induction L generalizing i with
  | nil => simp [digit]
  | cons d L ih =>
    cases i with
    | zero => simp [digit, Nat.ofDigits_cons, Nat.mod_eq_of_lt (h d (by simp))]
    | succ i =>
      rw [digit, pow_succ', ← Nat.div_div_eq_div_mul,
        Nat.ofDigits_div_eq_ofDigits_tail (by omega) _ h]
      exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) i

theorem read_digits {g : ℕ} (hg : 1 < g) (a i : ℕ) :
    digit g a i = (g.digits a)[i]?.getD 0 := by
  simpa only [Nat.ofDigits_digits] using read_list hg (g.digits a) (fun _ hx => Nat.digits_lt_base hg hx) i

theorem read_vector {g n : ℕ} (hg : 1 < g) {w : ℕ → ℕ}
    (hw : ∀ i < n, w i < g) (i : ℕ) :
    digit g (Nat.ofDigits g (vector n w)) i = if i < n then w i else 0 := by
  rw [read_list hg]
  · by_cases hi : i < n <;> simp [vector, hi]
  · intro x hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    exact hw _ j.isLt

theorem canonical {g n : ℕ} (hg : 1 < g) (hn : 0 < n) {w : ℕ → ℕ}
    (hw : ∀ i < n, w i < g) (h₀ : w 0 ≠ 0)
    (hs : ∀ i < n, w (n-1-i) = w i) :
    g.digits (Nat.ofDigits g (vector n w)) = vector n w ∧
      Green95.IsPalindrome g (Nat.ofDigits g (vector n w)) := by
  have hd : g.digits (Nat.ofDigits g (vector n w)) = vector n w := by
    apply Nat.digits_ofDigits g hg
    · intro x hx
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
      exact hw _ j.isLt
    · intro h
      rw [List.getLast_eq_getElem]
      simpa [vector] using (hs 0 hn ▸ h₀ : w (n-1-0) ≠ 0)
  refine ⟨hd, ?_⟩
  rw [Green95.IsPalindrome, hd]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simpa [vector, List.getElem_reverse] using hs i (by simpa [vector] using hj)

theorem mirror {g n a : ℕ} (hg : 1 < g) (ha : Green95.IsPalindrome g a)
    (hl : (g.digits a).length = n) {i : ℕ} (hi : i < n) :
    digit g a (n-1-i) = digit g a i := by
  have hi' : i < (g.digits a).length := by omega
  have hj' : n-1-i < (g.digits a).length := by omega
  have h := congrArg (fun l : List ℕ => l[i]?.getD 0) ha
  rw [read_digits hg, read_digits hg]
  rw [List.getElem?_eq_getElem hj', List.getElem?_eq_getElem hi']
  simpa [List.getElem?_eq_getElem, List.getElem_reverse, hl, hi, hi', hj'] using h

end Green95CanonicalPalindromeDigits
