import Mathlib.Tactic

/-! Opposite residues represented by two squares modulo a power of two
must belong to the final binary layer. -/
namespace Arxiv.«2211.10788».NormEuler

private theorem square_eight (a : ℕ) : a^2%8=0 ∨ a^2%8=1 ∨ a^2%8=4 := by
  have h := Nat.mod_lt a (by decide : 0<8)
  rw [Nat.pow_mod a 2 8]
  interval_cases a%8 <;> decide

private theorem even_of_four (a b c d : ℕ) (h : 8∣a^2+b^2+c^2+d^2) : 2∣a := by
  have p := square_eight a
  have q := square_eight b
  have r := square_eight c
  have s := square_eight d
  have v : a^2%8+b^2%8+c^2%8+d^2%8≡0 [MOD 8] :=
    (((Nat.mod_modEq _ _).add (Nat.mod_modEq _ _)).add (Nat.mod_modEq _ _)).add (Nat.mod_modEq _ _) |>.trans
        (Nat.modEq_zero_iff_dvd.mpr h)
  have u := (Nat.modEq_zero_iff_dvd.mp v)
  have na : 2∣a^2 := by omega
  exact Nat.prime_two.dvd_of_dvd_pow na

theorem opposite_squares_divisibility (k a b c d : ℕ) (h : 2^(k+1)∣a^2+b^2+c^2+d^2) :
    2^k∣a^2+b^2 := by
  induction k using Nat.strong_induction_on generalizing a b c d with
  | h k ih =>
    match k with
    | 0 => simp
    | 1 =>
      have u := square_eight a
      have v := square_eight b
      have w := square_eight c
      have z := square_eight d
      norm_num at h ⊢
      omega
    | k+2 =>
      have sub : 8∣2^(k+2+1) := by
        rw [show k+2+1=k+3 by omega,pow_add];exact dvd_mul_left _ _
      have e := sub.trans h
      obtain ⟨A,rfl⟩ := even_of_four a b c d e
      obtain ⟨B,rfl⟩ := even_of_four b c d (2*A) (by simpa only [add_comm,add_left_comm,add_assoc] using e)
      obtain ⟨C,rfl⟩ := even_of_four c d (2*A) (2*B) (by simpa only [add_comm,add_left_comm,add_assoc] using e)
      obtain ⟨D,rfl⟩ := even_of_four d (2*A) (2*B) (2*C) (by simpa only [add_comm,add_left_comm,add_assoc] using e)
      have v : 2^(k+1)∣A^2+B^2+C^2+D^2 := by
        apply (Nat.mul_dvd_mul_iff_left (by decide : 0<4)).mp
        convert h using 1 <;> ring
      obtain ⟨s,eq⟩ := ih k (by omega) A B C D v
      exact ⟨s,by rw [show (2*A)^2+(2*B)^2=4*(A^2+B^2) by ring,eq];ring⟩

#print axioms opposite_squares_divisibility
end Arxiv.«2211.10788».NormEuler
