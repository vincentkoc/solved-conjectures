import Erdos41RadixCompletions

/-! Cutting a deterministic least-significant-digit-first program at an
arbitrary layer. Transitions may depend on the layer and on the word length. -/

namespace Erdos41DigitCutStates

variable {Q : Type*}

def readDigits (b : ℕ) (step : ℕ → Q → ℕ → Q) : ℕ → ℕ → Q → ℕ → Q
  | 0, _, q, _ => q
  | d+1, i, q, x => readDigits b step d (i+1) (step i q (x%b)) (x/b)

theorem append (b : ℕ) (step : ℕ → Q → ℕ → Q) (j k i : ℕ) (q : Q) (x : ℕ) :
    readDigits b step (j+k) i q x =
      readDigits b step k (i+j) (readDigits b step j i q x) (x / b^j) := by
  induction j generalizing i q x with
  | zero => simp [readDigits]
  | succ j ih =>
    rw [Nat.succ_add]
    simp only [readDigits,ih,Nat.div_div_eq_div_mul, pow_succ]
    congr 1 <;> first | omega | ring_nf

theorem low_digits {b : ℕ} (bp : 0 < b) (step : ℕ → Q → ℕ → Q) (j i : ℕ)
    (q : Q) (x t : ℕ) :
    readDigits b step j i q (x+b^j*t) = readDigits b step j i q x := by
  induction j generalizing i q x with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ',Nat.mul_assoc]
    simp only [readDigits,Nat.add_mul_mod_self_left,Nat.add_mul_div_left _ _ bp]
    exact ih _ _ _

theorem cut {b : ℕ} (bp : 0 < b) (step : ℕ → Q → ℕ → Q) (j k : ℕ)
    (q : Q) {p : ℕ} (hp : p < b^j) (t : ℕ) :
    readDigits b step (j+k) 0 q (p+b^j*t) =
      readDigits b step k j (readDigits b step j 0 q p) t := by
  rw [append,low_digits bp,Nat.add_mul_div_left _ _ (pow_pos bp j),Nat.div_eq_of_lt hp]
  simp

def Recognizes (A : Set ℕ) (b L : ℕ) (step : ℕ → Q → ℕ → Q) (start : Q)
    (accept : Q → Prop) : Prop :=
  ∀ x < b^L, x ∈ A ↔ accept (readDigits b step L 0 start x)

end Erdos41DigitCutStates
