import Green5InvariantProductFreeClassification
import Green5ProjectivePointCoset

/-! # Exact invariant extremizers and symmetry breaking for unrestricted extremizers -/

open scoped MatrixGroups
open Green5RegularTraceClasses Green5UnipotentOrbits Green5UnipotentExclusions
open Green5NegativeOrbitProduct Green5NormalTraceFamilies Green5NegativeOrbitCardinality
open Green5InvariantProductFreeClassification Green5ProjectivePointCoset

namespace Green5InvariantExtremizers

variable {p : ℕ} [Fact p.Prime]

def maxSize (p : ℕ) := if p%4 = 3 then (p ^ 2+1)/2 else 1

theorem card_family (hp : 7 ≤ p) {t : ZMod p} (ht : t ≠ 0) : (family t).ncard = (p ^ 2+1)/2 := by
  have h := family_card (Green5FiniteQuadraticValues.two_ne (p := p) (by omega)) t ht
  rw [ZMod.card] at h
  omega

theorem central_eligible (hp : 7 ≤ p) : Eligible (p := p) {minusId (ZMod p)} :=
  ⟨central_free (Green5FiniteQuadraticValues.two_ne (by omega)), central_invariant⟩

theorem upper (hp : 7 ≤ p) {S : Set SL(2, ZMod p)} (hs : Eligible S) : S.ncard ≤ maxSize p := by
  by_cases h : p%4 = 3
  · rw [maxSize, if_pos h]
    rcases nonsquare_case hp h hs with he|he
    · exact (Set.ncard_le_ncard he).trans_eq (card_family hp one_ne_zero)
    · exact (Set.ncard_le_ncard he).trans_eq (card_family hp (neg_ne_zero.mpr one_ne_zero))
  · rw [maxSize, if_neg h]
    simpa using Set.ncard_le_ncard (square_case hp h hs)

theorem attained (hp : 7 ≤ p) :
    ∃ S : Set SL(2, ZMod p), Eligible S ∧ S.ncard = maxSize p := by
  by_cases h : p%4 = 3
  · exact ⟨family 1, eligible_family hp h one_ne_zero, by simp [maxSize, h, card_family hp one_ne_zero]⟩
  · exact ⟨{minusId (ZMod p)}, central_eligible hp, by simp [maxSize, h]⟩

theorem optimal_iff (hp : 7 ≤ p) (S : Set SL(2, ZMod p)) :
    MaximalFor (Eligible (p := p)) Set.ncard S ↔ Eligible S ∧ S.ncard = maxSize p := by
  constructor
  · intro h
    obtain ⟨T, hT, ht⟩ := attained hp
    have hu := upper hp h.1
    have hm := h.2 hT (hu.trans_eq ht.symm)
    exact ⟨h.1, hu.antisymm (ht ▸ hm)⟩
  · rintro ⟨h, he⟩
    exact ⟨h, fun _ ht _ ↦ (upper hp ht).trans_eq he.symm⟩

theorem unique_central (hp : 7 ≤ p) (hm : p%4 ≠ 3) (S : Set SL(2, ZMod p)) :
    MaximalFor (Eligible (p := p)) Set.ncard S ↔ S = {minusId (ZMod p)} := by
  rw [optimal_iff hp]
  constructor
  · rintro ⟨h, he⟩
    apply Set.eq_of_subset_of_ncard_le (square_case hp hm h)
    simp [he, maxSize, hm]
  · rintro rfl
    exact ⟨central_eligible hp, by simp [maxSize, hm]⟩

theorem two_extremizers (hp : 7 ≤ p) (hm : p%4 = 3) (S : Set SL(2, ZMod p)) :
    MaximalFor (Eligible (p := p)) Set.ncard S ↔ S = family (1:ZMod p) ∨ S = family (-1:ZMod p) := by
  rw [optimal_iff hp]
  constructor
  · rintro ⟨h, he⟩
    rw [maxSize, if_pos hm] at he
    rcases nonsquare_case hp hm h with h₁|h₂
    · exact Or.inl (Set.eq_of_subset_of_ncard_le h₁ (by rw [he, card_family hp one_ne_zero]))
    · exact Or.inr (Set.eq_of_subset_of_ncard_le h₂ (by rw [he, card_family hp (neg_ne_zero.mpr one_ne_zero)]))
  · rintro (rfl|rfl)
    · exact ⟨eligible_family hp hm one_ne_zero, by rw [maxSize, if_pos hm, card_family hp one_ne_zero]⟩
    · exact ⟨eligible_family hp hm (neg_ne_zero.mpr one_ne_zero), by
        rw [maxSize, if_pos hm, card_family hp (neg_ne_zero.mpr one_ne_zero)]⟩

theorem transporter_larger (hp : 7 ≤ p) : maxSize p < (transporter (ZMod p)).ncard := by
  rw [transporter_card, ZMod.card]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
  simp only [maxSize]
  split <;> rw [show 7+k-1 = 6+k by omega] <;> ring_nf <;> omega

theorem symmetry_breaking (hp : 7 ≤ p) (S : Set SL(2, ZMod p))
    (h : MaximalFor (IsProductFree (M := SL(2, ZMod p))) Set.ncard S) : ¬Invariant S := by
  intro hn
  have hu := upper hp (show Eligible S from ⟨h.1, hn⟩)
  have hs := hu.trans_lt (transporter_larger hp)
  exact hs.not_ge (h.2 (transporter_free (ZMod p)) hs.le)

end Green5InvariantExtremizers
