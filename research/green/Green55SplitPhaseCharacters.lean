import Mathlib

/-! # Orthogonality of the split-coordinate Fourier phases -/

open Finset
open scoped ComplexConjugate

namespace Green55SplitPhaseCharacters

abbrev V (p m : ℕ) := Fin m → ZMod p

variable {p m : ℕ} [NeZero p]

noncomputable def character (s : V p m) : AddChar (V p m) ℂ where
  toFun q := ZMod.stdAddChar (dotProduct s q)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by simp [dotProduct_add,AddChar.map_add_eq_mul]

theorem symmetric (s t : V p m) : character s t = character t s := by
  change ZMod.stdAddChar (dotProduct s t) = ZMod.stdAddChar (dotProduct t s)
  rw [dotProduct_comm]

theorem add_left (s t q : V p m) : character (s+t) q = character s q * character t q := by
  simp only [symmetric _ q,AddChar.map_add_eq_mul]

theorem sub_left (s t q : V p m) : character (s-t) q = character s q * conj (character t q) := by
  rw [sub_eq_add_neg,add_left,symmetric (-t) q,AddChar.map_neg_eq_conj,symmetric q t]

theorem trivial_iff (s : V p m) : character s = 0 ↔ s = 0 := by
  constructor
  · intro h
    funext i
    apply ZMod.injective_stdAddChar
    have ht := congrArg (fun ψ : AddChar (V p m) ℂ => ψ (Pi.single i 1)) h
    change ZMod.stdAddChar (dotProduct s (Pi.single i 1)) = 1 at ht
    simpa using ht
  · rintro rfl
    ext q
    change ZMod.stdAddChar (dotProduct 0 q) = 1
    simp

theorem orthogonal (s t : V p m) :
    ∑ q, character s q * conj (character t q) =
      if s = t then (Fintype.card (V p m) : ℂ) else 0 := by
  simp_rw [← sub_left]
  rw [AddChar.sum_eq_ite]
  simp [trivial_iff,sub_eq_zero]

noncomputable def transform (a : V p m → ℂ) (q : V p m) : ℂ :=
  ∑ t, a t * character t q

theorem inversion (a : V p m → ℂ) (s : V p m) :
    ∑ q, transform a q * conj (character s q) = (Fintype.card (V p m) : ℂ) * a s := by
  unfold transform
  simp only [Finset.sum_mul,mul_assoc]
  rw [sum_comm]
  simp only [← Finset.mul_sum,orthogonal]
  simp [mul_ite,mul_comm]

end Green55SplitPhaseCharacters

#print axioms Green55SplitPhaseCharacters.symmetric
#print axioms Green55SplitPhaseCharacters.add_left
#print axioms Green55SplitPhaseCharacters.sub_left
#print axioms Green55SplitPhaseCharacters.trivial_iff
#print axioms Green55SplitPhaseCharacters.orthogonal
#print axioms Green55SplitPhaseCharacters.inversion
