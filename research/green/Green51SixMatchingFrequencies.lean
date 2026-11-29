import Green51AllSixMatchings

/-! # Frequencies of the three nonzero tags -/

open Finset Green51SixBlocks
namespace Green51MatchingFrequency

def markSum (mask : Edge → Bool) (x : Assignment) := signal3 (fun j => mask (edgeAt x.1 j)) x.2

def freq (mask : Edge → Bool) (t : Tag) : ℕ :=
  ∑ b : Factor, multiplicity (fun j => mask (edgeAt b j)) t

theorem edgeAt_inj : ∀ b : Factor, ∀ j k, edgeAt b j=edgeAt b k → j=k := by decide +kernel

theorem three_equidistributed (mask : Edge → Bool) (t : Tag) (ht : t ≠ 0) :
    freq mask t = freq mask (1, 0) := sum_congr rfl (fun b _ => (tint_counts _ t ht).1)

private theorem from_sites (P : Finset Factor) (L : ℕ) (mask : Edge → Bool) (t : Tag)
    (sites : ∀ b ∈ P, L ≤ multiplicity (fun j => mask (edgeAt b j)) t) : P.card * L ≤ freq mask t := by
  calc
    _ = ∑ _b ∈ P, L := by simp
    _ ≤ ∑ b ∈ P, multiplicity (fun j => mask (edgeAt b j)) t := sum_le_sum sites
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

theorem colour_floor (mask : Edge → Bool) {e : Edge} (he : mask e=true) {t : Tag} (ht : t ≠ 0) :
    27 ≤ freq mask t := by
  classical
  by_cases more : ∃ f, f ≠ e ∧ mask f=true
  · obtain ⟨f, fe, hf⟩ := more
    let P := univ.filter fun b => e ∈ matching b ∨ f ∈ matching b
    have many : 5 ≤ P.card := union_count _ _ fe.symm
    have bound := from_sites P 6 mask t (by
      intro b hb
      apply (tint_counts _ _ ht).2.1
      rcases (mem_filter.mp hb).2 with ha|ha
      · obtain ⟨j, _, eq⟩ := mem_image.mp ha
        exact ⟨j, eq ▸ he⟩
      · obtain ⟨j, _, eq⟩ := mem_image.mp ha
        exact ⟨j, eq ▸ hf⟩)
    omega
  · let P := univ.filter (fun b => e ∈ matching b)
    have many : P.card=3 := edge_count e
    have bound := from_sites P 9 mask t (by
      intro b hb
      obtain ⟨j, _, eq⟩ := mem_image.mp (mem_filter.mp hb).2
      apply le_of_eq
      symm
      apply (tint_counts _ _ ht).2.2
      have single : (univ.filter fun k => mask (edgeAt b k)=true)={j} := by
        ext k
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        constructor
        · intro h
          apply edgeAt_inj b
          by_contra ne
          exact more ⟨edgeAt b k, fun e' => ne (e'.trans eq.symm), h⟩
        · rintro rfl
          rw [eq, he]
      rw [single, card_singleton])
    omega
theorem freq_eq (mask : Edge → Bool) (t : Tag) :
    freq mask t = (univ.filter (fun x : Assignment => markSum mask x=t)).card := by
  calc
    _ = ∑ b : Factor, ∑ r : Palette, if markSum mask (b, r)=t then (1 : ℕ) else 0 := by
      apply sum_congr rfl
      intro b _
      rw [sum_boole]
      rfl
    _ = ∑ x : Assignment, if markSum mask x=t then (1 : ℕ) else 0 := by
      rw [Fintype.sum_prod_type]
    _ = _ := by rw [sum_boole]; rfl

end Green51MatchingFrequency
#print axioms Green51MatchingFrequency.markSum
#print axioms Green51MatchingFrequency.freq
#print axioms Green51MatchingFrequency.edgeAt_inj
#print axioms Green51MatchingFrequency.three_equidistributed
#print axioms Green51MatchingFrequency.colour_floor
#print axioms Green51MatchingFrequency.freq_eq
