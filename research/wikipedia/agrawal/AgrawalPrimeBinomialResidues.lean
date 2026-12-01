import Mathlib

namespace AgrawalConjecture.HarmonicPeriods

/-- The intermediate coefficient of the prime binomial, divided by its prime. -/
def coefficient (p k : ℕ) : ℤ := (-1)^(p-k) * (p.choose k / p : ℕ)

private theorem previous_row {p : ℕ} [Fact p.Prime] {k : ℕ} (h : k < p) :
    ((p-1).choose k : ZMod p) = (-1)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp := (Fact.out : p.Prime)
    have hz : (p.choose (k+1) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff ..).2 (hp.dvd_choose_self (by omega) h)
    have hs : p-1+1=p := by have := hp.pos; omega
    have add := Nat.choose_succ_succ (p-1) k
    simp only [Nat.succ_eq_add_one,hs] at add
    have eq := congrArg (Nat.cast : ℕ → ZMod p) add
    simp only [Nat.cast_add,hz,ih (by omega)] at eq
    rw [pow_succ]
    linear_combination -eq

theorem coefficient_residue {p k : ℕ} [Fact p.Prime] (odd : Odd p) (lo : 0 < k) (hi : k < p) :
    (coefficient p k : ZMod p) = (k : ZMod p)⁻¹ := by
  have hp := (Fact.out : p.Prime)
  have hp1 : p-1+1=p := by have := hp.pos; omega
  have hk1 : k-1+1=k := by omega
  have divisor := hp.dvd_choose_self lo.ne' hi
  have ident := Nat.add_one_mul_choose_eq (p-1) (k-1)
  rw [hp1,hk1] at ident
  have quotient : (p.choose k / p)*k = (p-1).choose (k-1) := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    rw [← mul_assoc,Nat.mul_div_cancel' divisor,ident]
  have cast := congrArg (Nat.cast : ℕ → ZMod p) quotient
  simp only [Nat.cast_mul,previous_row (by omega : k-1<p)] at cast
  have kn : (k : ZMod p) ≠ 0 := by
    rw [ne_eq,ZMod.natCast_eq_zero_iff]; exact fun d => (Nat.le_of_dvd lo d).not_gt hi
  apply (mul_left_inj' kn).mp
  simp only [coefficient,Int.cast_mul,Int.cast_pow,Int.cast_neg,Int.cast_one,Int.cast_natCast,
    mul_assoc,cast, inv_mul_cancel₀ kn, ←pow_add]
  have ep : Even (p-k+(k-1)) := by obtain ⟨u,hu⟩ := odd; exact ⟨u,by omega⟩
  exact ep.neg_one_pow

#print axioms AgrawalConjecture.HarmonicPeriods.coefficient_residue
end AgrawalConjecture.HarmonicPeriods
