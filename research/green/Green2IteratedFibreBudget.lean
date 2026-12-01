import Green2DoubledResidueFibres
import Green2FiniteDoublingMultiplicity

/-! Sum the one-class estimate along successive doublings of the occupied residues. -/

namespace Green2IteratedFibreBudget

open Green2MidpointRunGaps Green2DoubledResidueFibres Green2FiniteDoublingMultiplicity

def mass (A : Finset ℤ) {h : ℕ} (R : Finset (ZMod h)) (j : ℕ) : ℕ :=
  ∑ r ∈ R, (fibre A (2^j * r)).card

theorem mass_zero (A : Finset ℤ) (h : ℕ) : mass A (occupied A h) 0 = A.card := by
  simpa [mass, fibre, occupied] using
    (Finset.card_eq_sum_card_image (fun x : ℤ => (x : ZMod h)) A).symm

theorem mass_cap (A : Finset ℤ) {h : ℕ} [NeZero h] (R : Finset (ZMod h)) (j : ℕ) :
    mass A R j ≤ 2^j * A.card := by
  apply count_fibres R A (fun r => (2 : ZMod h)^j * r) (fun x : ℤ => (x : ZMod h))
  intro b _
  simpa using slice_card (a := 2^j) (by positivity) R (b : ZMod h)

theorem mass_tail (A : Finset ℤ) {h : ℕ} (R : Finset (ZMod h)) (j : ℕ) :
    mass A R j ≤ R.card * A.card := by
  simpa [mass, fibre] using (Finset.sum_le_sum (s := R)
    (fun (r : ZMod h) _ => Finset.card_filter_le A (fun x : ℤ => (x : ZMod h) = 2^j*r)))

theorem step (A : Finset ℤ) {h : ℕ} (hh : 0 < h) (R : Finset (ZMod h)) (j : ℕ) :
    2 * mass A R j ≤ mass A R (j+1) +
      (2 * Green2.maxRestrictedSumAvoidingSubsetSize A + 1) * mass (starts A h) R (j+1) +
      2 * Green2.maxRestrictedSumAvoidingSubsetSize A * R.card := by
  let M := Green2.maxRestrictedSumAvoidingSubsetSize A
  have each (r : ZMod h) :
      2 * (fibre A (2^j*r)).card ≤ (fibre A (2^(j+1)*r)).card +
        (2*M+1)*(fibre (starts A h) (2^(j+1)*r)).card + 2*M := by
    have hr : 2*(2^j*r) = 2^(j+1)*r := by ring
    have hn := budget A hh (2^j*r)
    rw [hr] at hn
    dsimp [M]
    nlinarith only [hn]
  have hs := Finset.sum_le_sum (s := R) (fun r _ => each r)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    nsmul_eq_mul, Nat.cast_id] at hs
  rw [show 2 * (R.card * M) = 2*M*R.card by ring] at hs
  exact hs

theorem iterate (T : ℕ → ℕ) (C : ℕ)
    (stepBound : ∀ j, 2*T j ≤ T (j+1) + 2^(j+1)*C) (l : ℕ) :
    2^l * T 0 ≤ T l + 2^l * (l*C) := by
  induction l with
  | zero => simp
  | succ l ih =>
    calc
      2^(l+1) * T 0 = 2 * (2^l * T 0) := by ring
      _ ≤ 2 * (T l + 2^l * (l*C)) := Nat.mul_le_mul_left _ ih
      _ = 2 * T l + (2 * 2^l) * (l*C) := by ring
      _ ≤ (T (l+1) + 2^(l+1)*C) + (2 * 2^l) * (l*C) :=
        Nat.add_le_add_right (stepBound l) _
      _ = T (l+1) + 2^(l+1) * ((l+1)*C) := by ring

theorem boundary_iteration (A : Finset ℤ) {h : ℕ} (hh : 0 < h) (l : ℕ)
    (hl : 2 * (occupied A h).card ≤ 2^l) :
    A.card ≤ 2*l * ((4 * Green2.maxRestrictedSumAvoidingSubsetSize A + 1) *
      (starts A h).card) := by
  let R := occupied A h
  let K := (starts A h).card
  let M := Green2.maxRestrictedSumAvoidingSubsetSize A
  let C := (4*M+1)*K
  have : NeZero h := ⟨hh.ne'⟩
  have hs (j : ℕ) : 2 * mass A R j ≤ mass A R (j+1) + 2^(j+1)*C := by
    have hp : 0 < (2:ℕ)^(j+1) := by positivity
    have hx : R.card ≤ 2^(j+1)*K :=
      (occupied_card A hh).trans (Nat.le_mul_of_pos_left K hp)
    have hy := mass_cap (starts A h) R (j+1)
    have h1 := Nat.mul_le_mul_left (2*M+1) hy
    have h2 := Nat.mul_le_mul_left (2*M) hx
    have hz := step A hh R j
    change 2 * mass A R j ≤ mass A R (j+1) + (2*M+1)*_ + 2*M*R.card at hz
    change _ ≤ _ * (2^(j+1)*K) at h1
    dsimp [C]
    nlinarith only [hz,h1,h2]
  have hi := iterate (mass A R) C hs l
  have h0 : mass A R 0 = A.card := mass_zero A h
  rw [h0] at hi
  have ht := mass_tail A R l
  have hw : (2*R.card)*A.card ≤ 2^l*A.card := Nat.mul_le_mul_right _ hl
  have hprod : 2^l * A.card ≤ 2^l * (2*l*C) := by nlinarith only [hi,ht,hw]
  exact Nat.le_of_mul_le_mul_left hprod (by positivity)

end Green2IteratedFibreBudget
