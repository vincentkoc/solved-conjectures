import Green39GrowingPrimeProfile

/-! # The first order at which every cover and every test list fills the prime group -/

open Finset Real Green39ListExpansionMinimum Green39SimultaneousOrderProfile
open scoped Classical Pointwise

namespace Green39PrimeSaturationWindow

noncomputable def threshold {p : ℕ} [NeZero p] (k : ℕ) (A : Finset (ZMod p)) :=
  if ex : ∃ r,minimum k r A=p then Nat.find ex else p

theorem eventually_full {p k : ℕ} [NeZero p] {A : Finset (ZMod p)} (prime : p.Prime)
    (two : 2≤k) (fit : k≤p) (ne : A.Nonempty) : minimum k p A=p := by
  have lo := prime_tail (h:=0) (r:=p) prime (by omega : 0<k) fit ne (Nat.zero_le _)
  have more : p≤p*(k-1) := Nat.le_mul_of_pos_right _ (by omega)
  have bound : p ≤ minimum k 0 A+(p-0)*(k-1) := by simpa only [Nat.sub_zero] using more.trans (Nat.le_add_left _ (minimum k 0 A))
  rw [min_eq_left bound] at lo
  exact le_antisymm (by simpa using cap k p A) lo

theorem threshold_spec {p k : ℕ} [NeZero p] {A : Finset (ZMod p)} (prime : p.Prime)
    (two : 2≤k) (fit : k≤p) (ne : A.Nonempty) (r : ℕ) :
    minimum k r A=p ↔ threshold k A≤r := by
  have ex : ∃ r,minimum k r A=p := ⟨p,eventually_full prime two fit ne⟩
  rw [threshold,dif_pos ex]
  constructor
  · exact Nat.find_min' ex
  · intro hr
    have inc := monotone_order (by omega : 0<k) (by simpa using fit) ne hr
    rw [Nat.find_spec ex] at inc
    exact le_antisymm (by simpa using cap k r A) inc

theorem window {p k h r : ℕ} [NeZero p] {A : Finset (ZMod p)} {ε : ℝ}
    (prime : p.Prime) (two : 2≤k) (fit : k≤p) (ne : A.Nonempty)
    (good : primeWithin ε h k A) (hr : h≤r) :
    (((1+ε)*k*log k+(r:ℝ)*(k-1:ℕ)<p) → r<threshold k A) ∧
    (((p:ℝ)≤(1-ε)*k*log k+(r:ℝ)*(k-1:ℕ)) → threshold k A≤r) := by
  obtain ⟨lo,hi⟩ := good r hr
  have char := threshold_spec prime two fit ne r
  constructor
  · intro short
    apply lt_of_not_ge
    intro full
    rw [char.mpr full] at hi
    exact not_lt_of_ge (hi.trans (min_le_right ..)) short
  · intro long
    apply char.mp
    rw [min_eq_left long] at lo
    exact le_antisymm (by simpa using cap k r A) (by exact_mod_cast lo)

#print axioms eventually_full
#print axioms threshold_spec
#print axioms window

end Green39PrimeSaturationWindow
