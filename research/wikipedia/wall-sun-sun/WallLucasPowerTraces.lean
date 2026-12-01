import FormalConjectures.Wikipedia.WallSunSun
import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField

/-! Integer companion traces and the Lucas congruence used in the Wall–Sun–Sun test. -/

set_option pp.fullNames true

namespace WallSunSun.TraceCounts

open Matrix

def companion : Matrix (Fin 2) (Fin 2) ℤ := !![1, 1; 1, 0]

theorem square_formula (M : Matrix (Fin 2) (Fin 2) ℤ) :
    M ^ 2 = M.trace • M - M.det • 1 := by
  ext i j
  change (M ^ 2) i j = M.trace * M i j - M.det * (1 : Matrix (Fin 2) (Fin 2) ℤ) i j
  fin_cases i <;> fin_cases j <;>
    simp only [pow_two, Matrix.mul_apply, Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two,
      Matrix.one_apply, Matrix.diag_apply] <;>
    norm_num <;> ring

theorem power_trace (M : Matrix (Fin 2) (Fin 2) ℤ) (n : ℕ) :
    (M ^ n).trace = LucasSequence.V M.trace M.det n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [LucasSequence.V]
  | one => simp [LucasSequence.V]
  | more n h₀ h₁ =>
    rw [pow_add, square_formula, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.mul_one, ← pow_succ, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
      h₀, h₁]
    rfl

theorem companion_trace (n : ℕ) : (companion ^ n).trace = lucasNumber n := by
  simpa [companion, Matrix.trace, Fin.sum_univ_two, Matrix.det_fin_two, lucasNumber]
    using power_trace companion n

theorem multiple_trace {s : ℕ} (hs : Odd s) (m : ℕ) :
    lucasNumber (s * m) = LucasSequence.V (lucasNumber s) (-1) m := by
  rw [← companion_trace, pow_mul, power_trace, companion_trace, Matrix.det_pow]
  simp [companion, Matrix.det_fin_two, hs.neg_one_pow]

theorem prime_trace {p : ℕ} (hp : p.Prime) : lucasNumber p ≡ 1 [ZMOD (p : ℤ)] := by
  let : Fact p.Prime := ⟨hp⟩
  apply (ZMod.intCast_eq_intCast_iff _ _ _).mp
  let f := Int.castRingHom (ZMod p)
  have eq := ZMod.trace_pow_card (p := p) (companion.map f)
  rw [← companion_trace]
  change f (companion ^ p).trace = f 1
  rw [AddMonoidHom.map_trace, ← RingHom.mapMatrix_apply, map_pow]
  simpa [companion, Matrix.trace, Fin.sum_univ_two, f] using eq

#print axioms WallSunSun.TraceCounts.square_formula
#print axioms WallSunSun.TraceCounts.power_trace
#print axioms WallSunSun.TraceCounts.companion_trace
#print axioms WallSunSun.TraceCounts.multiple_trace
#print axioms WallSunSun.TraceCounts.prime_trace

end WallSunSun.TraceCounts
