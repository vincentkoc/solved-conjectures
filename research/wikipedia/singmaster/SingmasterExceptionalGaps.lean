import SingmasterTetrahedralGaps

/-! A three-quarter power bound in the row index, without a free cutoff. -/
namespace Singmaster.MultiplicityGaps

open Finset

open scoped Classical in
theorem bad_gap_fourth_power {A B : ℕ} (hA : 6 ≤ A) (hB : 2 ≤ B) :
    ((Ico A B).filter gapDefect).card ^ 4 ≤ 200^4 * 256 * B^3 := by
  classical
  have pos : 1 < B^3 := lt_of_lt_of_le (by omega : 1 < B)
    (le_self_pow₀ (by omega : 1 ≤ B) (by decide : 3 ≠ 0))
  have ex : ∃ L : ℕ, B^3 ≤ L^8 :=
    ⟨B^3,le_self_pow₀ pos.le (by decide : 8 ≠ 0)⟩
  let L := Nat.find ex
  have spec : B^3 ≤ L^8 := Nat.find_spec ex
  have two : 2 ≤ L := by
    by_contra! h
    have q : L=0 ∨ L=1 := by omega
    rcases q with h|h <;> rw [h] at spec <;> simp at spec <;> omega
  have prior : (L-1)^8 < B^3 := by
    have := Nat.find_min ex (show L-1 < L by omega)
    omega
  have grow : L^8 ≤ 256 * B^3 := calc
    L^8 ≤ (2*(L-1))^8 := Nat.pow_le_pow_left (by omega) _
    _ = 256*(L-1)^8 := by ring
    _ ≤ 256 * B^3 := Nat.mul_le_mul_left _ prior.le
  have q := bad_gap_count hA ((Nat.choose_le_pow B 3).trans spec)
  have small : 8+4*L ≤ 12*L := by omega
  have sqm := Nat.pow_le_pow_left small 2
  have large : 1 ≤ L^2 := (show 1 ≤ L by omega).trans (le_self_pow₀ (by omega : 1 ≤ L) (by decide : 2 ≠ 0))
  have count : ((Ico A B).filter gapDefect).card ≤ 200*L^2 := by
    nlinarith
  calc
    _ ≤ (200*L^2)^4 := Nat.pow_le_pow_left count 4
    _ = 200^4*L^8 := by ring
    _ ≤ 200^4*(256*B^3) := Nat.mul_le_mul_left _ grow
    _ = _ := by ring

#print axioms Singmaster.MultiplicityGaps.bad_gap_fourth_power

end Singmaster.MultiplicityGaps
