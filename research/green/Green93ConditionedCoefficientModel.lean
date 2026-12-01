import FormalConjectures.GreensOpenProblems.«93»

/-! Exact finite event probabilities in the conditioned coefficient model of Green 93. -/

open Polynomial Finset Green93
open scoped Classical

namespace Green93ConditionedCoefficientModel

noncomputable def probability (n : ℕ) (E : ℤ[X] → Prop) : ℝ :=
  ((univ.filter fun a : Fin n → Fin 2 =>
    (monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0 ∧ E (monicPoly fun j => (a j : ℕ))).card : ℝ) /
    (univ.filter fun a : Fin n → Fin 2 => (monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0).card

theorem irreducible (n : ℕ) : probability n Irreducible = irreducibleProb 1 n := rfl

def bit (b : Bool) : Fin 2 := if b then 1 else 0

def encode {m : ℕ} (w : Fin m → Bool) : Fin (m+1) → Fin 2 := Fin.cons 1 (fun j => bit (w j))

def decode {m : ℕ} (a : Fin (m+1) → Fin 2) : Fin m → Bool := fun j => decide (a j.succ = 1)

theorem decode_encode {m : ℕ} (w : Fin m → Bool) : decode (encode w) = w := by
  funext j
  cases h : w j <;> simp [decode, encode, bit, h]

theorem encode_decode {m : ℕ} {a : Fin (m+1) → Fin 2} (h : a 0 = 1) :
    encode (decode a) = a := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simpa [encode] using h.symm
  · have hb (b : Fin 2) : bit (decide (b = 1)) = b := by fin_cases b <;> decide
    exact hb (a j.succ)

theorem coeff_zero {m : ℕ} (a : Fin (m+1) → Fin 2) :
    (monicPoly fun j => (a j : ℕ)).coeff 0 = ((a 0).val : ℤ) := by
  rw [monicPoly, Fin.sum_univ_succ]
  simp [finsetSum_coeff, coeff_X_pow]

theorem nonzero_iff {m : ℕ} (a : Fin (m+1) → Fin 2) :
    (monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0 ↔ a 0 = 1 := by
  rw [coeff_zero]
  generalize a 0 = b
  fin_cases b <;> decide

noncomputable def word {m : ℕ} (w : Fin m → Bool) : ℤ[X] :=
  monicPoly fun j => ((encode w) j).val

theorem count {m : ℕ} (E : ℤ[X] → Prop) :
    (univ.filter fun w : Fin m → Bool => E (word w)).card =
    (univ.filter fun a : Fin (m+1) → Fin 2 => (monicPoly fun j => (a j : ℕ)).coeff 0 ≠ 0 ∧
      E (monicPoly fun j => (a j : ℕ))).card := by
  apply card_bij (fun w _ => encode w)
  · intro w hw
    simp only [mem_filter, mem_univ, true_and, nonzero_iff] at hw ⊢
    exact ⟨by simp [encode], hw⟩
  · intro w _ v _ h
    simpa only [decode_encode] using congrArg decode h
  · intro a ha
    simp only [mem_filter, mem_univ, true_and, nonzero_iff] at ha
    have e := encode_decode ha.1
    refine ⟨decode a, ?_, e⟩
    apply mem_filter.mpr
    exact ⟨mem_univ _, by simpa only [word, e] using ha.2⟩

theorem probability_words (m : ℕ) (E : ℤ[X] → Prop) :
    probability (m+1) E = ((univ.filter fun w : Fin m → Bool => E (word w)).card : ℝ) /
      Fintype.card (Fin m → Bool) := by
  have h := count (m := m) (fun _ => True)
  simp only [and_true] at h
  unfold probability
  rw [← count E, ← h]
  simp

end Green93ConditionedCoefficientModel
