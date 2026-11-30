import Green39SmallPeriodDoublings

/-! # A sparse, small-doubling set of effective periods -/

open Finset Green39SmallPeriodDoublings Green39TemplateLossProfile
open scoped Classical Pointwise

namespace Green39LowDoublingScale

theorem find_scale {p : ℕ} [NeZero p] (hp : p.Prime) (T : Finset (ZMod p)) {L N : ℕ}
    (zero : 0 ∈ near T L) (room : 2*(2^N*L) ≤ T.card) (fit : 2*T.card ≤ p)
    (density : 200*L < (50+N)*(near T L).card) :
    ∃ j < N, ∃ B : Finset (ZMod p),
      near T L ⊆ B ∧ B ⊆ near T (2^j*L) ∧ B.card ≤ 4*(2^N*L) ∧
        25*(B+B).card ≤ 51*B.card := by
  let H := near T L
  let u := fun j => (iter H j).card
  have upper : u N ≤ 4*(2^N*L) := size hp T L N room fit
  have mass : 200*L < (50+N)*u 0 := density
  have budget : 50*u N < (50+N)*2^N*u 0 := by
    calc
      _ ≤ 50*(4*(2^N*L)) := Nat.mul_le_mul_left _ upper
      _ = 2^N*(200*L) := by ring
      _ < 2^N*((50+N)*u 0) := Nat.mul_lt_mul_of_pos_left mass (pow_pos (by decide) _)
      _ = _ := by ring
  obtain ⟨j,hj,small⟩ := select u budget
  have powle : 2^j*L ≤ 2^N*L := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hj.le)
  exact ⟨j,hj,iter H j,increasing H zero j,contained T L j,
    (size hp T L j (le_trans (Nat.mul_le_mul_left _ powle) room) fit).trans
      (Nat.mul_le_mul_left _ powle),small⟩

#print axioms find_scale

end Green39LowDoublingScale
