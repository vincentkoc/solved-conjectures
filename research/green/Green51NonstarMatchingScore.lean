import Green51PartialMatchingSigns

/-! # The extremal negative sign and the gap away from vertex stars -/

open Finset Green51SixBlocks Green51MatchingFrequency Green51PartialMatchings
namespace Green51MatchingDeficits

def HasCentre (H : Finset Edge) : Prop := ∃ v : Site, ∀ e ∈ H, v ∈ endpoints e

theorem hit_count (H : Finset Edge) (b : Factor) : hits H b = ((H ∩ matching b).card : ℤ) := by
  simp [hits, factorEntry, filter_mem_eq_inter]

private theorem disjoint_in_factor : ∀ e j : Edge, Disjoint (endpoints e) (endpoints j) →
    ∃ b : Factor, e ∈ matching b ∧ j ∈ matching b := by
  decide +kernel

private theorem centred_of_single_hits (H : Finset Edge) (sz : H.card = 5)
    (one : ∀ b, hits H b = 1) : HasCentre H := by
  let A := H.image endpoints
  have size : A.card = 5 := (card_image_of_injective _ endpoints_injective).trans sz
  have meet (e j : Edge) (he : e ∈ H) (hj : j ∈ H) : ¬Disjoint (endpoints e) (endpoints j) := by
    intro dis
    have ne : e ≠ j := by
      rintro rfl
      have h := disjoint_self.mp dis
      have c := endpoints_card e
      simp [h] at c
    obtain ⟨b,eb,jb⟩ := disjoint_in_factor e j dis
    have cap := card_le_card (show ({e,j} : Finset Edge) ⊆ H ∩ matching b from
      insert_subset (mem_inter.mpr ⟨he,eb⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hj,jb⟩)))
    have num := one b
    rw [hit_count] at num
    rw [card_pair ne] at cap
    omega
  obtain ⟨v,hv⟩ := pair_star A (fun U h => by obtain ⟨e,_,rfl⟩ := mem_image.mp h; exact endpoints_card e)
    (fun U h V j => by
      obtain ⟨e,he,rfl⟩ := mem_image.mp h
      obtain ⟨f,hf,rfl⟩ := mem_image.mp j
      exact meet _ _ he hf) (by omega)
  exact ⟨v,fun e he => hv _ (mem_image_of_mem _ he)⟩

theorem nonstar_score (H : Finset Edge) (outside : ¬ HasCentre H) :
    -63 ≤ ∑ x : Choice, paritySign H x := by
  classical
  let indicator (b : Factor) (j : ℤ) : ℤ := if hits H b=j then 1 else 0
  let count (j : ℤ) : ℤ := ∑ b, indicator b j
  have pos (j : ℤ) : 0 ≤ count j := sum_nonneg fun b _ => by simp [indicator]; split <;> decide
  have possible (b : Factor) : hits H b = 0 ∨ hits H b = 1 ∨ hits H b = 2 ∨ hits H b = 3 := by
    have lim := card_le_card (show H ∩ matching b ⊆ matching b from inter_subset_right)
    rw [(factors b).1] at lim
    rw [hit_count]
    omega
  have degrees (b : Factor) : hits H b = 1 - indicator b 0 + indicator b 2 + 2*indicator b 3 := by
    rcases possible b with h|h|h|h <;> norm_num [indicator,h]
  have row (b : Factor) : (∑ s, paritySign H (b,s)) =
      -5 + 4*(3*indicator b 0 + 2*indicator b 2 + indicator b 3) := by
    rw [signed_row]
    rcases possible b with h|h|h|h <;> norm_num [indicator,h]
  have dh := (totals H).1
  simp_rw [degrees] at dh
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul,
    Fintype.card_fin, Nat.cast_ofNat, mul_one] at dh
  change (15 : ℤ) - count 0 + count 2 + 2 * count 3 = 3 * H.card at dh
  rw [Fintype.sum_prod_type]
  simp_rw [row]
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul,
    Fintype.card_fin, Nat.cast_ofNat]
  change -63 ≤ (15:ℤ)*(-5) + 4*(3*count 0 + 2*count 2 + count 3)
  by_contra! bad
  have c0 := pos 0
  have c2 := pos 2
  have c3 := pos 3
  have z : count 0=0 ∧ count 2=0 ∧ count 3=0 ∧ H.card=5 := by omega
  have absent (j : ℤ) (zero : count j = 0) (b : Factor) : hits H b ≠ j := by
    intro hj
    have le := single_le_sum (fun a (_ : a ∈ (univ : Finset Factor)) =>
      show 0 ≤ indicator a j by unfold indicator; split <;> decide) (mem_univ b)
    change indicator b j ≤ count j at le
    simp [indicator,hj,zero] at le
  apply outside
  apply centred_of_single_hits H z.2.2.2
  intro b
  rcases possible b with h|h|h|h
  · exact (absent 0 z.1 b h).elim
  · exact h
  · exact (absent 2 z.2.1 b h).elim
  · exact (absent 3 z.2.2.1 b h).elim

end Green51MatchingDeficits
#print axioms Green51MatchingDeficits.HasCentre
#print axioms Green51MatchingDeficits.hit_count
#print axioms Green51MatchingDeficits.nonstar_score
