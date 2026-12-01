import Green51RandomCubicCoverageWindow

/-! # a bounded-width transition for every Frobenius power -/

open scoped Pointwise

open Finset Green51FibreBalance Green51PowerOrbitOptima Green51EvenRelationCovers
open scoped Classical

namespace Green51RandomCubicWindow

theorem finite_window {P : ℚ} (hP : 0 ≤ P) {M n t : ℕ}
    (low : 1-(M:ℚ)*(1/2:ℚ)^n ≤ P) (high : P*(1+(M:ℚ)*(1/2:ℚ)^n) ≤ 1) :
    (2^(n+t) ≤ M → P*(2:ℚ)^t ≤ 1) ∧ (M*2^t ≤ 2^n → (1-P)*(2:ℚ)^t ≤ 1) := by
  have den : 0<(2:ℚ)^n := by positivity
  have ht : 0<(2:ℚ)^t := by positivity
  have eq : (M:ℚ)*(1/2:ℚ)^n=M/(2:ℚ)^n := by rw [div_pow,one_pow];ring
  rw [eq] at low high
  constructor
  · intro small
    have a : (2:ℚ)^(n+t) ≤ M := by exact_mod_cast small
    have b : (2:ℚ)^t ≤ M/(2:ℚ)^n := (le_div_iff₀ den).mpr (by simpa [pow_add,mul_comm] using a)
    exact (mul_le_mul_of_nonneg_left (by linarith : (2:ℚ)^t ≤ 1+M/(2:ℚ)^n) hP).trans high
  · intro large
    have a : (M:ℚ)*(2:ℚ)^t ≤ 2^n := by exact_mod_cast large
    have b := mul_le_mul_of_nonneg_right (by linarith : 1-P ≤ M/(2:ℚ)^n) ht.le
    apply b.trans
    rw [div_mul_eq_mul_div,div_le_one den]
    exact a

variable {I K : Type*} [Fintype I] [Field K] [CharP K 2] [Algebra F K] [Fintype K]

theorem dyadic {m : ℕ} (hm : 2 ≤ m) (dim : Fintype.card K=2^m) (z : I → K) (e t : ℕ) :
    let P := ((allCovers z e).card:ℚ)/Fintype.card (I → Kˣ×K)
    let M := (orbit K (2^(e+m)-3)).card*Fintype.card K
    (2^(Fintype.card I+t) ≤ M → P*(2:ℚ)^t ≤ 1) ∧
      (M*2^t ≤ 2^Fintype.card I → (1-P)*(2:ℚ)^t ≤ 1) := by
  have test := original hm dim z e
  apply finite_window (by positivity)
  · simpa only [Nat.cast_mul] using test.1
  · simpa only [Nat.cast_mul] using test.2

end Green51RandomCubicWindow

#print axioms Green51RandomCubicWindow.finite_window
#print axioms Green51RandomCubicWindow.dyadic
