import Mathlib

/-! Small integer bases give strict two-sum repairs at the original cyclic order. -/

open Finset
open scoped Pointwise

namespace Green33PrimeRepair

/-- Residues not attained by ordinary two-sums, with the diagonal allowed. -/
def holes {q : ℕ} [NeZero q] (A : Finset (ZMod q)) : Finset (ZMod q) :=
  univ \ (A + A)

/-- In addition to ordinary holes, include every possible diagonal-only residue. -/
def targets {q : ℕ} [NeZero q] (A : Finset (ZMod q)) : Finset (ZMod q) :=
  holes A ∪ A.image (fun a => a + a)

theorem targets_card {q : ℕ} [NeZero q] (A : Finset (ZMod q)) :
    (targets A).card ≤ (holes A).card + A.card :=
  (card_union_le ..).trans (Nat.add_le_add_left card_image_le _)

/-- Positive integer representatives, including a representative of the zero residue. -/
def positiveLifts {q : ℕ} [NeZero q] (E : Finset (ZMod q)) : Finset ℕ :=
  E.image fun x => (x - 1).val + 1

theorem positiveLifts_subset {q n : ℕ} [NeZero q] (hqn : q ≤ n) (E : Finset (ZMod q)) :
    positiveLifts E ⊆ Icc 1 n := by
  intro v hv
  obtain ⟨x, _, rfl⟩ := mem_image.mp hv
  exact mem_Icc.mpr ⟨by omega, (Nat.succ_le_of_lt (ZMod.val_lt _)).trans hqn⟩

/-- Opposite translates of the integer basis give distinct summands. -/
def shifts (q : ℕ) (B : Finset ℤ) : Finset (ZMod q) :=
  B.image (fun a : ℤ => (a : ZMod q) + 1) ∪ B.image (fun a : ℤ => (a : ZMod q) - 1)

theorem shifts_card (q : ℕ) (B : Finset ℤ) : (shifts q B).card ≤ 2 * B.card := by
  unfold shifts
  rw [two_mul]
  exact (card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le)

theorem covers_target {q : ℕ} [NeZero q] (hq : 4 < q) {E : Finset (ZMod q)}
    {B : Finset ℤ} (hc : (positiveLifts E).map Nat.castEmbedding ⊆ B + B)
    {x : ZMod q} (hx : x ∈ E) :
    ∃ a ∈ shifts q B, ∃ b ∈ shifts q B, a ≠ b ∧ a + b = x := by
  have hm : ((↑((x - 1).val + 1 : ℕ) : ℤ)) ∈ (positiveLifts E).map Nat.castEmbedding :=
    mem_map.mpr ⟨_, mem_image.mpr ⟨x, hx, rfl⟩, rfl⟩
  obtain ⟨c, hcB, d, hdB, hsum⟩ := mem_add.mp (hc hm)
  have hs : (c : ZMod q) + d = x := by
    simpa using congrArg (Int.castRingHom (ZMod q)) hsum
  have hp (v : ℤ) (hv : v ∈ B) : (v : ZMod q) + 1 ∈ shifts q B :=
    mem_union_left _ (mem_image.mpr ⟨v, hv, rfl⟩)
  have hn (v : ℤ) (hv : v ∈ B) : (v : ZMod q) - 1 ∈ shifts q B :=
    mem_union_right _ (mem_image.mpr ⟨v, hv, rfl⟩)
  by_cases h : (c : ZMod q) + 1 = d - 1
  · refine ⟨_, hp d hdB, _, hn c hcB, ?_, by linear_combination hs⟩
    intro h'
    have h4 : (4 : ZMod q) = 0 := by linear_combination h + h'
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 4) hq) ((ZMod.natCast_eq_zero_iff 4 q).mp h4)
  · exact ⟨_, hp c hcB, _, hn d hdB, h, by linear_combination hs⟩

theorem repair {q : ℕ} [NeZero q] (hq : 4 < q) (A : Finset (ZMod q))
    (B : Finset ℤ) (hc : (positiveLifts (targets A)).map Nat.castEmbedding ⊆ B + B) :
    ∃ S : Finset (ZMod q), A ⊆ S ∧ S.card ≤ A.card + 2 * B.card ∧
      ∀ x, ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ a + b = x := by
  refine ⟨A ∪ shifts q B, subset_union_left, (card_union_le ..).trans
    (Nat.add_le_add_left (shifts_card ..) _), fun x => ?_⟩
  by_cases hx : x ∈ targets A
  · obtain ⟨a, ha, b, hb, hab, hs⟩ := covers_target hq hc hx
    exact ⟨_, mem_union_right _ ha, _, mem_union_right _ hb, hab, hs⟩
  · have hs : x ∈ A + A := by
      by_contra hn
      exact hx (mem_union_left _ (mem_sdiff.mpr ⟨mem_univ _, hn⟩))
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hs
    refine ⟨_, mem_union_left _ ha, _, mem_union_left _ hb, ?_, rfl⟩
    rintro rfl
    exact hx (mem_union_right _ (mem_image.mpr ⟨a, ha, rfl⟩))

end Green33PrimeRepair

#print axioms Green33PrimeRepair.repair
#print axioms Green33PrimeRepair.covers_target
