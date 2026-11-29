import Green53BalancedColumnWords

/-! # Counting near-central words for arbitrary centres -/

open scoped Pointwise

namespace Green53AlignedBallPatterns
open Finset Green53Threshold
open scoped Classical
variable {J : Type*} [Fintype J] {m : ℕ}

noncomputable def slab (c : Fin m → J → F) (r : ℕ) : Finset (J → F) :=
  univ.filter fun x => ∀ i, |∑ j, spin (c i j)*spin (x j)| ≤ r

theorem layers_cost (c : Fin m → J → F) (k : (Fin m → F) → ℕ)
    (middle : ∀ t, (block c t).card.choose (k t)=(block c t).card.choose ((block c t).card/2)) :
    2^(Fintype.card J) ≤ (Fintype.card J+1)^(2^m)*(layerWords c k).card := by
  classical
  let s (t : Fin m → F) := (block c t).card
  have total : ∑ t, s t = Fintype.card J := by
    simpa [s,block] using (card_eq_sum_card_fiberwise (s:=univ) (t:=univ)
      (f:=column c) (fun j _ => mem_univ _)).symm
  have cost (t : Fin m → F) : 2^s t ≤ (Fintype.card J+1)*(s t).choose (k t) := by
    rw [show (s t).choose (k t)=(s t).choose (s t/2) from middle t]
    exact (central_cost (s t)).trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right (card_le_univ _) 1))
  calc
    _ = ∏ t, 2^s t := by rw [prod_pow_eq_pow_sum,total]
    _ ≤ ∏ t, (Fintype.card J+1)*(s t).choose (k t) := prod_le_prod' fun t _ => cost t
    _ = _ := by
      rw [prod_mul_distrib]
      simp [layerWords,Fintype.card_piFinset,s,show Fintype.card F=2 by decide]

/-- At least a reciprocal polynomial fraction of all words have every signed
row sum within the row count of zero, uniformly in the centres. -/
theorem balanced_words (c : Fin m → J → F) :
    2^(Fintype.card J) ≤ (Fintype.card J+1)^(2^m)*(slab c m).card := by
  classical
  obtain ⟨k,central,balance⟩ := quotas (fun t => (block c t).card)
  apply (layers_cost c k (fun t => (central t).2)).trans
  apply Nat.mul_le_mul_left
  apply card_le_card_of_injOn (word c) _ (word_injective c k)
  intro f hf
  apply mem_filter.mpr ⟨mem_univ _,?_⟩
  intro i
  have grouped : ∑ t, ∑ j ∈ block c t, spin (c i j)*spin (word c f j) =
      ∑ j, spin (c i j)*spin (word c f j) :=
    sum_fiberwise_of_maps_to (s:=univ) (t:=univ) (g:=column c) (fun j _ => mem_univ _) _
  rw [←grouped]
  simpa only [block_score hf] using balance i
end Green53AlignedBallPatterns

#print axioms Green53AlignedBallPatterns.slab
#print axioms Green53AlignedBallPatterns.layers_cost
#print axioms Green53AlignedBallPatterns.balanced_words
