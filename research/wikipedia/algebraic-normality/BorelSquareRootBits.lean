import BorelBinarySquareWeight
import BorelRadicalNonzeroDigits

/-! The number of binary ones of a nonsquare integer's square root, including Borel's square root of two. -/

set_option pp.fullNames true

namespace AlgebraicNormality.RadicalDigits

noncomputable def oneBits (x : ℝ) (N : ℕ) : ℕ :=
  ((Finset.range N).filter fun j => NormalNumber.digitSeq 2 x j = 1).card

theorem binary_nonzero_eq (x : ℝ) (N : ℕ) : nonzeroDigits 2 x N = oneBits x N := by
  unfold nonzeroDigits oneBits
  apply congrArg Finset.card
  apply Finset.filter_congr
  intro j _
  have h : NormalNumber.digitSeq 2 x j < 2 := Nat.mod_lt _ (by decide)
  omega

theorem sqrt_bits {a C : ℕ} (ha : ¬IsSquare a)
    (hC : 2 * Real.sqrt (a : ℝ) ≤ (2 : ℝ)^C) (N : ℕ) :
    2*(N-C) ≤ (weight 2 a.sqrt + oneBits (Real.sqrt a) N) *
      (weight 2 a.sqrt + oneBits (Real.sqrt a) N + 1) := by
  have hpos : 0 < a := by
    by_contra! hz
    apply ha
    rw [show a = 0 by omega]
    exact ⟨0, by simp⟩
  have hx : 0 < Real.sqrt (a : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hpos)
  have hi := irrational_sqrt_natCast_iff.mpr ha
  have hc : (1 : ℝ)*2*(Real.sqrt a)^(2-1 : ℕ) ≤ (2 : ℝ)^C := by simpa using hC
  obtain ⟨lo, up⟩ := radical_rounding (b := 2) (q := 1) (d := 2) (a := a) (C := C)
    (by decide) (by decide) (by decide) hx hi (by simp [Real.sq_sqrt]) (by simpa using hc) N
  by_cases hN : C ≤ N
  · have hE : (2-1)*N+C ≤ 2*N := by omega
    have h := borrow_lower (by decide : 2 ≤ 2) hpos hE lo up
    have dif : 2*N - ((2-1)*N+C) = N-C := by omega
    rw [dif] at h
    simp only [Nat.reduceSub, one_mul] at h
    have mass := binary_square (scaledFloor 2 (Real.sqrt a) N)
    have p := prefix_weight (by decide : 2 ≤ 2) (Real.sqrt a) hx.le N
    rw [Real.nat_floor_real_sqrt_eq_nat_sqrt] at p
    have ds := digit_sum_le_count (by decide : 2 ≤ 2) (Real.sqrt a) N
    rw [binary_nonzero_eq] at ds
    simp only [Nat.reduceSub, one_mul] at ds
    have ws : weight 2 (scaledFloor 2 (Real.sqrt a) N) ≤ weight 2 a.sqrt + oneBits (Real.sqrt a) N := by omega
    exact (Nat.mul_le_mul_left 2 h).trans (mass.trans (Nat.mul_le_mul ws (by omega)))
  · simp [Nat.sub_eq_zero_of_le (by omega : N ≤ C)]

theorem sqrt_two_original (N : ℕ) :
    AlgebraicNormality.IsIrrationalAlgebraic (Real.sqrt 2) ∧
      2*(N-2) ≤ (1 + oneBits (Real.sqrt 2) N) * (2 + oneBits (Real.sqrt 2) N) := by
  constructor
  · refine ⟨IsAlgebraic.of_pow (n := 2) (by decide) ?_, irrational_sqrt_two⟩
    rw [Real.sq_sqrt (by norm_num)]
    exact isAlgebraic_natCast (R := ℚ) 2
  · have h := sqrt_bits (a := 2) (C := 2) Nat.prime_two.not_isSquare (by
      norm_num
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]) N
    have w : weight 2 (Nat.sqrt 2) = 1 := by
      rw [Nat.sqrt_two, weight_split (by decide : 2 ≤ 2)]
      simp [weight]
    rw [w] at h
    simpa only [Nat.cast_ofNat, show ∀ k : ℕ, 1 + k + 1 = 2 + k by omega] using h

theorem sqrt_two_lower {N : ℕ} (hN : 6 ≤ N) :
    Real.sqrt (2 * (N : ℝ)) ≤ (oneBits (Real.sqrt 2) N : ℝ) + 2 := by
  let D := oneBits (Real.sqrt 2) N
  have h : 2*(N-2) ≤ (1+D)*(2+D) := (sqrt_two_original N).2
  have d : 2 ≤ D := by
    by_contra! hd
    have ub := Nat.mul_le_mul (show 1+D ≤ 2 by omega) (show 2+D ≤ 3 by omega)
    omega
  have hc : N-2+2 = N := by omega
  have bound : 2*N ≤ (D+2)^2 := by nlinarith
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity, by exact_mod_cast bound⟩

#print axioms AlgebraicNormality.RadicalDigits.sqrt_two_lower
#print axioms AlgebraicNormality.RadicalDigits.binary_nonzero_eq
#print axioms AlgebraicNormality.RadicalDigits.sqrt_bits
#print axioms AlgebraicNormality.RadicalDigits.sqrt_two_original

end AlgebraicNormality.RadicalDigits
