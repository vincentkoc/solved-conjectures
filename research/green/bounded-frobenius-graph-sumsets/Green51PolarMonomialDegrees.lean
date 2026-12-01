import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Order.GroupWithZero.Basic

/-! # The leading degree after trace rotation of a polarized odd monomial -/


namespace Green51ReducedTrace

theorem peak_le {d D s L : ℕ} (bound : d ≤ D) :
    (d - 2^s)*2^(L-s) ≤ (D-1)*2^L := by
  apply Nat.mul_le_mul
  · have pos : 1 ≤ (2:ℕ)^s := Nat.one_le_two_pow
    omega
  · exact Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)

theorem peak_eq {d D s L : ℕ} (bound : d ≤ D) (large : 1 < D) :
    (d-2^s)*2^(L-s) = (D-1)*2^L ↔ d = D ∧ s = 0 := by
  constructor
  · intro h
    have top : 0 < (2:ℕ)^L := Nat.pow_pos (by decide)
    have equal : d-2^s = D-1 := by
      have small : 1 ≤ (2:ℕ)^s := Nat.one_le_two_pow
      by_contra no
      have lt : d-2^s < D-1 := by omega
      have scale : (2:ℕ)^(L-s) ≤ 2^L := Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)
      have strict := (Nat.mul_le_mul_left (d-2^s) scale).trans_lt (Nat.mul_lt_mul_of_pos_right lt top)
      omega
    have hzero : s = 0 := by
      by_contra nz
      have two : 1 < (2:ℕ)^s := one_lt_pow₀ (by decide) nz
      omega
    simp only [hzero,pow_zero] at equal
    exact ⟨by omega,hzero⟩
  · rintro ⟨rfl,rfl⟩
    simp

end Green51ReducedTrace

#print axioms Green51ReducedTrace.peak_le
#print axioms Green51ReducedTrace.peak_eq
