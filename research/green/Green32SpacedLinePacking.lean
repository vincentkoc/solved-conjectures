import Mathlib

/-! # Packing separated projections in an integer interval -/

namespace Green32SpacedLinePacking

open Finset

theorem bins {α : Type*} (S : Finset α) (f : α → ℤ) {a : ℤ} {s D : ℕ}
    (inside : ∀ x ∈ S, a ≤ f x ∧ f x ≤ a+s)
    (apart : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (D:ℤ) < |f x-f y|) :
    S.card ≤ s/(D+1)+1 := by
  classical
  let pos (x : α) := (f x-a).toNat
  have val {x} (hx : x ∈ S) : (pos x : ℤ) = f x-a :=
    Int.toNat_of_nonneg (by have := (inside x hx).1; omega)
  rw [← card_range (s/(D+1)+1)]
  apply card_le_card_of_injOn (fun x => pos x/(D+1))
  · intro x hx
    have h := (inside x hx).2
    have h' : pos x ≤ s := by have := val hx; omega
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right h'))
  · intro x hx y hy eq
    by_contra ne
    have far := apart x hx y hy ne
    change pos x/(D+1) = pos y/(D+1) at eq
    have xx := Nat.mod_add_div (pos x) (D+1)
    have yy := Nat.mod_add_div (pos y) (D+1)
    rw [eq] at xx
    have mx : pos x % (D+1) < D+1 := Nat.mod_lt _ (by omega)
    have my : pos y % (D+1) < D+1 := Nat.mod_lt _ (by omega)
    generalize pos x % (D+1) = rx at xx mx
    generalize pos y % (D+1) = ry at yy my
    generalize (D+1)*(pos y/(D+1)) = shift at xx yy
    have xi := val hx
    have yi := val hy
    rcases le_total (f x) (f y) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)] at far
      omega
    · rw [abs_of_nonneg (sub_nonneg.mpr h)] at far
      omega

end Green32SpacedLinePacking

#print axioms Green32SpacedLinePacking.bins
