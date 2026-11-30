import RowlandWindowCoordinates

/-! A multiple of every jump cannot lie strictly above the initial coordinate
and at or below the final coordinate of a block. -/

open Finset

namespace RowlandSequence.IncrementWindows

theorem avoids_multiple {M A H : ℕ} (hm : 0 < M)
    (hd : ∀ j < H, rowlandDiff (A+j+2) ∣ M) :
    coord (A+H) < coord A + M := by
  let L := M * (coord A / M + 1)
  have hmod := Nat.mod_lt (coord A) hm
  have hrep := Nat.mod_add_div (coord A) M
  have hlo : coord A < L := by dsimp [L]; rw [Nat.mul_succ]; omega
  have hhi : L ≤ coord A + M := by dsimp [L]; rw [Nat.mul_succ]; omega
  have aux : ∀ j ≤ H, coord (A+j) < L := by
    intro j
    induction j with
    | zero => simpa using fun _ : 0 ≤ H => hlo
    | succ j ih =>
      intro hj
      have prev := ih (by omega)
      let g := (A+j+2).gcd (coord (A+j))
      have hM : g ∣ M := by simpa [g, increment] using hd j (by omega)
      have hL : g ∣ L := hM.trans (dvd_mul_right M _)
      have hdiff := Nat.dvd_sub hL (Nat.gcd_dvd_right (A+j+2) (coord (A+j)))
      have bound := Nat.le_of_dvd (show 0 < L - coord (A+j) by omega) hdiff
      have pos : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
      change coord (A+j) + g - 1 < L
      change g ≤ _ at bound
      omega
  exact (aux H le_rfl).trans_le hhi

/-- Every sufficiently long physical window contains an actual increment outside
the divisors of the prescribed integer. -/
theorem escapes {A K M : ℕ} (hA : 3 ≤ A) (hm : 0 < M) (hK : 2*A + M ≤ K + 2) :
    ∃ n ∈ Ioc A K, ¬ rowlandDiff n ∣ M := by
  by_contra! h
  have hd : ∀ j < K-A, rowlandDiff (A-1+j+2) ∣ M := by
    intro j hj
    exact h _ (mem_Ioc.mpr ⟨by omega, by omega⟩)
  have hb := avoids_multiple hm hd
  have hu := upper (A-3)
  have hl := lower (K-1)
  rw [show A-3+2 = A-1 by omega] at hu
  rw [show A-1+(K-A) = K-1 by omega] at hb
  omega

#print axioms RowlandSequence.IncrementWindows.avoids_multiple
#print axioms RowlandSequence.IncrementWindows.escapes

end RowlandSequence.IncrementWindows
