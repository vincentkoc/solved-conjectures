import HosoyaFourSquaresDyadicSeparation

/-! A common translation coordinate preserves separation of the two
orientations in every binary layer. -/
namespace Arxiv.«2211.10788».NormEuler

theorem scaled_squares_divisibility (k x a b c d : ℕ)
    (h : 2^(k+1)∣x*(a^2+b^2+c^2+d^2)) : 2^k∣x*(a^2+b^2) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    by_cases even : 2∣x
    · obtain ⟨v,rfl⟩ := even
      rw [pow_succ,mul_comm _ 2,mul_assoc,Nat.mul_dvd_mul_iff_left (by decide : 0<2)] at h
      rw [pow_succ,mul_comm _ 2,mul_assoc,Nat.mul_dvd_mul_iff_left (by decide : 0<2)]
      exact ih v h
    · have cop := (Nat.prime_two.coprime_iff_not_dvd.mpr even).pow_left (k+1+1)
      exact dvd_mul_of_dvd_right (opposite_squares_divisibility _ a b c d (cop.dvd_of_dvd_mul_left h)) x

#print axioms scaled_squares_divisibility
end Arxiv.«2211.10788».NormEuler
