import PollockOriginalResidues

/-! The local constant is attained at every power of five. -/
namespace PollocksConjecture.LocalPairs

open Finset

private theorem five_forces : ∀ x y : ZMod 5,
    scaled x+scaled y=2 → x=2 ∧ y=2 := by decide

theorem five_power_exact (k : ℕ) : (tetraSeconds (5^(k+1)) 2).card=5^k := by
  classical
  have classify {b : ℕ} (hb : b ∈ tetraSeconds (5^(k+1)) 2) :
      b < 5^(k+1) ∧ b%5=1 := by
    obtain ⟨inRange,a,_,eq⟩ := mem_filter.mp hb
    have red := Nat.ModEq.of_dvd (dvd_pow_self 5 (Nat.succ_ne_zero k)) eq
    have lift := (ZMod.natCast_eq_natCast_iff _ _ _).mpr red
    rw [Nat.cast_add,progression_cast,progression_cast] at lift
    have val := (five_forces _ _ lift).2
    have one : (b : ZMod 5)=1 := by linear_combination val
    have residue : b%5=(1 : ZMod 5).val := by simpa [ZMod.val_natCast] using congrArg ZMod.val one
    exact ⟨mem_range.mp inRange,residue.trans (by decide)⟩
  have upper : (tetraSeconds (5^(k+1)) 2).card ≤ (range (5^k)).card := by
    apply card_le_card_of_injOn (fun b => b/5)
    · intro b hb
      apply mem_range.mpr
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 5)).mpr
      simpa only [pow_succ] using (classify hb).1
    · intro a ha b hb eq
      change a/5=b/5 at eq
      have am := Nat.mod_add_div a 5
      have bm := Nat.mod_add_div b 5
      have := (classify ha).2
      have := (classify hb).2
      omega
  rw [card_range] at upper
  have lower := original_residue_count (5^(k+1)) 2 (by positivity)
  simp only [Nat.primeFactors_prime_pow (Nat.succ_ne_zero k) (by decide : Nat.Prime 5),
    card_singleton,pow_one] at lower
  have p : 5^(k+1)=5^k*5 := pow_succ _ _
  omega

#print axioms PollocksConjecture.LocalPairs.five_power_exact

end PollocksConjecture.LocalPairs
