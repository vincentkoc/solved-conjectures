import BunyakovskyOriginalInputs

/-! # Injecting a sifted progression into original polynomial inputs -/

open Finset Polynomial CunninghamChain.BrunBlocks
namespace Bunyakovsky.AlmostPrimeValues

theorem dyadic_transfer (f : ℤ[X]) (hs : SchinzelCondition {f}) {b W H J B L X N : ℕ}
    (hW : 0<W) (hH : 1<H)
    (small : ∀ p, p.Prime → p≤H → ∀ t : ℕ, ¬(p:ℤ) ∣ f.eval (b+W*(t:ℤ)))
    (away : ∀ p, p.Prime → H<p → ¬p∣W)
    (room : b+W*N ≤ X) (hL : 0 < L) (hB : B ≤ level H J)
    (height : (∑ i ∈ f.support,(f.coeff i).natAbs) ≤ level H J)
    (scale : 2*X ≤ (level H J)^L) :
    let a := b+W*(X/W+1)
    (survivors (forbidden f a W) N H J).card ≤ (goodInputs f B L X).card := by
  classical
  let u := X/W+1
  let a := b+W*u
  let F (t : ℕ) := a+W*t
  apply card_le_card_of_injOn F
  · intro t ht
    obtain ⟨tlt,clear⟩ := (survivor_iff (forbidden f a W) (by omega : 0<H)).mp ht
    have lower : X < W*u := by
      simpa only [u,Nat.mul_comm W] using (Nat.div_lt_iff_lt_mul hW).mp (Nat.lt_succ_self (X/W))
    have upper : F t ≤ b+X+W*N := by
      have h := Nat.div_mul_le_self X W
      calc
        F t = b+(X/W)*W+W*(t+1) := by dsimp [F,a,u]; ring
        _ ≤ _ := Nat.add_le_add (Nat.add_le_add_left h b) (Nat.mul_le_mul_left W tlt)
    have lb : H ≤ level H J := by
      simpa only [level,pow_zero,pow_one] using (level_mono (by omega : 0<H)) (Nat.zero_le J)
    apply certify_input (hH.trans_le lb) hL hB height ⟨by dsimp [F,a]; omega,by omega⟩ scale
    intro p hp hz hd
    by_cases low : p≤H
    · have rep : F t = b+W*(u+t) := by dsimp [F,a]; ring
      apply small p hp low (u+t)
      simpa only [rep,Nat.cast_add,Nat.cast_mul] using hd
    · apply clear p hp (by omega) hz
      apply (hit_iff hs hp (away p hp (by omega))).mpr
      simpa only [F,Nat.cast_add,Nat.cast_mul] using hd
  · intro i _ j _ e
    change a+W*i=a+W*j at e
    exact Nat.eq_of_mul_eq_mul_left hW (Nat.add_left_cancel e)

end Bunyakovsky.AlmostPrimeValues

#print axioms Bunyakovsky.AlmostPrimeValues.dyadic_transfer
