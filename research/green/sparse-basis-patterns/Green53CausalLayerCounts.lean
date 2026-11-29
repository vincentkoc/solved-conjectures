import Green53CausalLayerScores

/-! # Counting signings across successive coordinate layers -/

open scoped Pointwise

namespace Green53SparseFrameReadings
open Finset
open scoped Classical
variable {J : Type*} [Fintype J] {m : ℕ}

theorem signDen_mono (m D : ℕ) {a b : ℕ} (h : a ≤ b) :
    signDen m D a ≤ signDen m D b := by
  unfold signDen
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.sqrt_le_sqrt h) 1) _)

/-- Every previous assignment admits the stated fraction of signings on this layer. -/
def layer_fraction (col : J → ℕ) (a : (J → F) → Fin m → J → ℤ) (B C : ℕ) : Prop :=
  ∀ k (x : J → F), 2^(layer col k).card ≤ C*(univ.filter fun u : layer col k → F =>
    ∀ i, |weightedScore (fun j : layer col k => a x i j.val) u| ≤ B).card

theorem fixed_fraction (col : J → ℕ) (a : (J → F) → Fin m → J → ℤ) (D : ℕ)
    (bounded : ∀ x i j, -(D:ℤ) ≤ a x i j ∧ a x i j ≤ D) :
    layer_fraction col a (signed_bound m D) (signDen m D (Fintype.card J)) := by
  classical
  intro k x
  have hit := balanced_integer (fun i (j : layer col k) => a x i j.val) D (fun i j => bounded x i j.val)
  rw [Fintype.card_coe] at hit
  apply hit.trans
  apply Nat.mul_le_mul (signDen_mono m D (show (layer col k).card ≤ Fintype.card J from card_le_univ _))
  apply card_le_card
  intro u hu
  exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2⟩

theorem prefix_step (col : J → ℕ) (a : (J → F) → Fin m → J → ℤ) (B C k : ℕ)
    (causal : earlier col a) (fraction : layer_fraction col a B C) :
    (prefixWords col a B k).card ≤ C*(prefixWords col a B (k+1)).card := by
  classical
  apply patch_count (layer col k)
  intro x hx
  apply (fraction k x).trans
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro u hu
  refine mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  intro l hl i
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hl) with lt|heq
  · rw [past_patch col a causal x k l lt u i]
    exact (mem_filter.mp hx).2 l lt i
  · subst l
    rw [stage_patch col a causal x k u i]
    exact (mem_filter.mp hu).2 i

theorem prefix_count (col : J → ℕ) (a : (J → F) → Fin m → J → ℤ) (B C : ℕ)
    (causal : earlier col a) (fraction : layer_fraction col a B C) (k : ℕ) :
    2^Fintype.card J ≤ C^k*(prefixWords col a B k).card := by
  induction k with
  | zero => simp [prefixWords,Fintype.card_fun,show Fintype.card F=2 by decide]
  | succ k ih =>
    refine ih.trans ((Nat.mul_le_mul_left _ (prefix_step col a B C k causal fraction)).trans_eq ?_)
    rw [pow_succ,Nat.mul_assoc]
end Green53SparseFrameReadings

#print axioms Green53SparseFrameReadings.signDen_mono
#print axioms Green53SparseFrameReadings.prefix_step
#print axioms Green53SparseFrameReadings.prefix_count
#print axioms Green53SparseFrameReadings.layer_fraction
#print axioms Green53SparseFrameReadings.fixed_fraction
