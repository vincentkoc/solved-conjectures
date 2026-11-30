import SierpinskiSquareCharacterProduct

/-! # Divisor residue classes modulo three and four -/

namespace SierpinskiEgyptianFractionConjecture.FixedFirst
open Finset

private def signAt (t r : ℕ) : ℤ := if r=1 then 1 else if r=t-1 then -1 else 0

/-- The unique nontrivial real character of the units modulo three or four. -/
def smallCharacter (t : ℕ) (modulus : t=3 ∨ t=4) : ℕ →*₀ ℤ where
  toFun n := signAt t (n%t)
  map_zero' := by rcases modulus with rfl|rfl <;> decide
  map_one' := by rcases modulus with rfl|rfl <;> decide
  map_mul' a b := by
    rw [Nat.mul_mod]
    rcases modulus with rfl|rfl
    · have a3 := Nat.mod_lt a (by decide : 0 < 3)
      have b3 := Nat.mod_lt b (by decide : 0 < 3)
      interval_cases a%3 <;> interval_cases b%3 <;> decide
    · have a4 := Nat.mod_lt a (by decide : 0 < 4)
      have b4 := Nat.mod_lt b (by decide : 0 < 4)
      interval_cases a%4 <;> interval_cases b%4 <;> decide

private theorem residues {t m : ℕ} (modulus : t=3 ∨ t=4) (cop : t.Coprime m) :
    m%t=1 ∨ m%t=t-1 := by
  have h : Nat.gcd t (m%t)=1 := by simpa [Nat.gcd_rec t m, Nat.gcd_comm] using cop.gcd_eq_one
  rcases modulus with rfl|rfl
  · have := Nat.mod_lt m (by decide : 0 < 3)
    interval_cases eq:m%3 <;> norm_num [eq] at *
  · have := Nat.mod_lt m (by decide : 0 < 4)
    interval_cases eq:m%4 <;> norm_num [eq] at *

def bias (A t : ℕ) : ℤ :=
  ∏ p ∈ A.primeFactors, if p%t=1 then (2*A.factorization p+1:ℤ) else 1

theorem divisor_bias {t A : ℕ} (modulus : t=3 ∨ t=4) (cop : t.Coprime A) (ha : A ≠ 0) :
    ∑ d ∈ (A^2).divisors, smallCharacter t modulus d=bias A t := by
  have signs (p : ℕ) (hp : p ∈ A.primeFactors) :
      smallCharacter t modulus p=1 ∨ smallCharacter t modulus p= -1 := by
    obtain h|h := residues modulus (cop.coprime_dvd_right (Nat.dvd_of_mem_primeFactors hp))
    · left; simp [smallCharacter,signAt,h]
    · right; rcases modulus with rfl|rfl <;> simp [smallCharacter,signAt,h]
  rw [square_character_product _ ha signs]
  apply prod_congr rfl
  intro p hp
  by_cases eq : p%t=1
  · simp [smallCharacter,signAt,eq]
  · by_cases neg : p%t=t-1 <;> simp [smallCharacter,signAt,eq,neg]

/-- The two possible unit residues give the exact indicator of the eligible class. -/
theorem residue_indicator {t A d : ℕ} (modulus : t=3 ∨ t=4)
    (cop : t.Coprime d) (rA : A%t=5%t) :
    (if t ∣ A+d then (2:ℤ) else 0)=
      1 + (if t=3 then 1 else -1)*smallCharacter t modulus d := by
  obtain h|h := residues modulus cop <;> rcases modulus with rfl|rfl <;>
    simp [Nat.dvd_iff_mod_eq_zero,Nat.add_mod,rA,h,smallCharacter,signAt]

end SierpinskiEgyptianFractionConjecture.FixedFirst

#print axioms SierpinskiEgyptianFractionConjecture.FixedFirst.divisor_bias
#print axioms SierpinskiEgyptianFractionConjecture.FixedFirst.residue_indicator
