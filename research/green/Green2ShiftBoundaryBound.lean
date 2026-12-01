import Green2IteratedFibreBudget

/-! Translation boundary estimates for Green's restricted sum-avoiding maximum. -/

namespace Green2ShiftBoundaryBound

open Green2MidpointRunGaps Green2DoubledResidueFibres Green2FiniteDoublingMultiplicity
  Green2IteratedFibreBudget

def boundary (A : Finset ℤ) (t : ℤ) : ℕ :=
  ((A.image (fun x => x+t)) \ A).card

theorem starts_eq_sdiff (A : Finset ℤ) (t : ℤ) :
    starts A t = A \ A.image (fun x => x+t) := by
  ext x
  simp only [starts, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_image]
  constructor
  · rintro ⟨hx,hn⟩
    refine ⟨hx, ?_⟩
    rintro ⟨a,ha,rfl⟩
    exact hn (by simpa using ha)
  · rintro ⟨hx,hn⟩
    exact ⟨hx, fun hp => hn ⟨x-t, hp, by omega⟩⟩

theorem boundary_starts (A : Finset ℤ) (t : ℤ) :
    boundary A t = (starts A t).card := by
  rw [starts_eq_sdiff]
  apply Finset.card_sdiff_comm
  exact Finset.card_image_of_injective _ (fun _ _ he => by omega)

theorem boundary_neg (A : Finset ℤ) (t : ℤ) : boundary A (-t) = boundary A t := by
  rw [boundary_starts A t]
  have he : A.image (fun x => x + -t) \ A = (starts A t).image (fun x => x-t) := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_image, starts, Finset.mem_filter]
    constructor
    · rintro ⟨⟨a,ha,rfl⟩,hn⟩
      exact ⟨a, ⟨ha, by simpa [sub_eq_add_neg] using hn⟩, by omega⟩
    · rintro ⟨a,⟨ha,hn⟩,rfl⟩
      exact ⟨⟨a,ha,by omega⟩,hn⟩
  unfold boundary
  rw [he]
  exact Finset.card_image_of_injective _ (fun _ _ he => by omega)

theorem absolute_boundary (A : Finset ℤ) (t : ℤ) :
    boundary A t = (starts A (t.natAbs : ℤ)).card := by
  cases t with
  | ofNat n => exact boundary_starts A n
  | negSucc n => exact (boundary_neg A ((n+1 : ℕ) : ℤ)).trans (boundary_starts A _)

theorem all_shifts (A : Finset ℤ) (t : ℤ) (ht : t ≠ 0) :
    A.card ≤ 2*(Nat.log 2 (boundary A t)+2) *
      ((4*Green2.maxRestrictedSumAvoidingSubsetSize A+1) * boundary A t) := by
  rw [absolute_boundary]
  apply boundary_iteration A (Int.natAbs_pos.mpr ht)
  have hs := occupied_card A (Int.natAbs_pos.mpr ht)
  have hl := Nat.lt_pow_succ_log_self (b := 2) (by decide) (starts A (t.natAbs : ℤ)).card
  rw [show Nat.log 2 (starts A (t.natAbs : ℤ)).card + 2 =
    (Nat.log 2 (starts A (t.natAbs : ℤ)).card).succ + 1 by omega, pow_succ]
  omega

theorem odd_shifts (A : Finset ℤ) (t : ℤ) (ho : Odd t.natAbs) :
    A.card ≤ (4*Green2.maxRestrictedSumAvoidingSubsetSize A+1) * boundary A t := by
  let h := t.natAbs
  have hh : 0 < h := by obtain ⟨a,ha⟩ := ho; dsimp [h]; omega
  let R := occupied A h
  let M := Green2.maxRestrictedSumAvoidingSubsetSize A
  let K := (starts A h).card
  have cap (B : Finset ℤ) : mass B R 1 ≤ B.card := by
    simpa [mass, fibre] using (count_fibres R B (fun r => 2*r)
      (fun x : ℤ => (x : ZMod h)) 1 (fun b _ => odd_slice_card ho R (b : ZMod h)))
  have hz := step A hh R 0
  rw [show mass A R 0 = A.card from mass_zero A h] at hz
  have h1 := cap A
  have h2 := Nat.mul_le_mul_left (2*M+1) (cap (starts A h))
  have h3 := Nat.mul_le_mul_left (2*M) (occupied_card A hh)
  rw [absolute_boundary]
  change A.card ≤ (4*M+1)*K
  change 2*A.card ≤ mass A R 1 + (2*M+1)*mass (starts A h) R 1 + 2*M*R.card at hz
  change _ ≤ (2*M+1)*K at h2
  change 2*M*R.card ≤ 2*M*K at h3
  nlinarith only [hz,h1,h2,h3]

end Green2ShiftBoundaryBound
