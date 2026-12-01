import Green23PrimitiveCongruentLegs
import Green23RootsOfTwoModuli

/-! Odd moduli on which a primitive pair of legs can have the same residue. -/

namespace Green23SplitModuli

open Green23RootsOfTwoModuli Green23PrimitiveCongruentLegs

def Admissible (q : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ q → p % 8 = 1 ∨ p % 8 = 7

theorem admissible_dvd {a b : ℕ} (h : Admissible b) (hab : a ∣ b) : Admissible a :=
  fun p hp hd ↦ h p hp (hd.trans hab)

theorem odd_of_admissible {q : ℕ} (h : Admissible q) : q.Coprime 2 := by
  apply Nat.Coprime.symm
  apply Nat.prime_two.coprime_iff_not_dvd.mpr
  intro d
  have hx := h 2 Nat.prime_two d
  omega

theorem square_of_admissible (q : ℕ) : Admissible q → IsSquare (2 : ZMod q) := by
  induction q using Nat.recOnPrimeCoprime with
  | zero =>
    intro h
    have := h 2 Nat.prime_two (dvd_zero _)
    omega
  | prime_pow p e hp =>
    intro h
    by_cases he : e = 0
    · subst e; rw [pow_zero]; exact ⟨0, Subsingleton.elim _ _⟩
    have hs := h p hp (dvd_pow_self p he)
    have hp2 : p ≠ 2 := by rintro rfl; omega
    have : Fact p.Prime := ⟨hp⟩
    exact lift_prime_power hp hp2 ((ZMod.exists_sq_eq_two_iff hp2).mpr hs) _
  | coprime a b _ _ co ia ib =>
    intro h
    exact square_prod co (ia (admissible_dvd h (dvd_mul_right _ _)))
      (ib (admissible_dvd h (dvd_mul_left _ _)))

theorem large_even_parameter {q : ℕ} (hq : 0 < q) (h : Admissible q) (B : ℕ) :
    ∃ t : ℕ, B+1 < t ∧ Even t ∧ (t^2:ℕ) ≡ 2*t+1 [MOD q] := by
  have : NeZero q := ⟨hq.ne'⟩
  obtain ⟨u, hu⟩ := square_of_admissible q h
  let a := Nat.chineseRemainder (odd_of_admissible h).symm 0 (u+1).val
  let t := a.val + 2*q*(B+2)
  have ht : (t : ZMod q) = u+1 := by
    have ha := (ZMod.natCast_eq_natCast_iff _ _ _).mpr a.property.2
    simpa [t, ZMod.natCast_self, ZMod.natCast_zmod_val] using ha
  refine ⟨t, ?_, ?_, (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
  · dsimp [t]; nlinarith only [hq, Nat.zero_le a.val, Nat.zero_le B]
  · have ha := a.property.1
    change a.val % 2 = 0 % 2 at ha
    exact (Nat.even_iff.mpr ha).add (((even_two (α := ℕ)).mul_right q).mul_right (B+2))
  · push_cast
    rw [ht]
    linear_combination -hu

end Green23SplitModuli
