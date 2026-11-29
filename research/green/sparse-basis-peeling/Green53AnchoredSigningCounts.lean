import Green53CausalLayerCounts

/-! # Successive signing counts with a protected initial event -/

open scoped Pointwise

namespace Green53HeavyBasisWindows
open Finset Green53SparseFrameReadings
open scoped Classical
variable {J : Type*} [Fintype J] {m : ℕ}

/-- The lower layers may already be constrained by an event that all later
coordinate updates preserve. -/
theorem anchored_step (col : J → ℕ) (a : (J → F) → Fin m → J → ℤ) (B C k : ℕ)
    (causal : earlier col a) (fraction : layer_fraction col a B C) (G : Finset (J → F))
    (stable : ∀ x∈G, ∀ u : layer col k → F, patch (layer col k) x u ∈ G) :
    (G ∩ prefixWords col a B k).card ≤ C*(G ∩ prefixWords col a B (k+1)).card := by
  classical
  apply patch_count (layer col k)
  intro x hx
  apply (fraction k x).trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro u hu
  refine mem_filter.mpr ⟨mem_univ _,mem_inter.mpr ⟨stable x (mem_inter.mp hx).1 u,?_⟩⟩
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  intro l hl i
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hl) with lt|eq
  · rw [past_patch col a causal x k l lt u i]
    exact (mem_filter.mp (mem_inter.mp hx).2).2 l lt i
  · subst l
    rw [stage_patch col a causal x k u i]
    exact (mem_filter.mp hu).2 i

theorem anchored_count (col : J → ℕ) (a : (J → F) → Fin m → J → ℤ) (B C : ℕ)
    (causal : earlier col a) (fraction : layer_fraction col a B C) (G : Finset (J → F))
    (start : G⊆prefixWords col a B 1)
    (stable : ∀ k, 0<k → ∀ x∈G, ∀ u : layer col k → F, patch (layer col k) x u ∈ G) (l : ℕ) :
    G.card ≤ C^l*(G ∩ prefixWords col a B (l+1)).card := by
  classical
  induction l with
  | zero => simpa [inter_eq_left.mpr start]
  | succ l ih =>
    have step := anchored_step col a B C (l+1) causal fraction G (stable _ (Nat.zero_lt_succ _))
    apply ih.trans
    calc
      _ ≤ C^l*(C*(G ∩ prefixWords col a B (l+1+1)).card) := Nat.mul_le_mul_left _ step
      _ = _ := by rw [pow_succ,Nat.mul_assoc]
end Green53HeavyBasisWindows

#print axioms Green53HeavyBasisWindows.anchored_step
#print axioms Green53HeavyBasisWindows.anchored_count
