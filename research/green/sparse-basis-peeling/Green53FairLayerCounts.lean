import Green53SignClassFlips

/-! # Counting signings while the cumulative integer reading stays bounded -/

open scoped Pointwise

namespace Green53FiniteSigningTypes
open Finset Green53SparseFrameReadings
open scoped Classical
variable {J : Type*} [Fintype J] {m : ℕ}

noncomputable def reachable (col : J → ℕ) (a : (J → F) → Fin m → J → ℤ) (H k : ℕ) :=
  univ.filter fun x => feasible (scoreBox m H) (cumulative col a x k)

theorem fair_step (col : J → ℕ) (a : (J → F) → Fin m → J → ℤ) (H C k : ℕ)
    (causal : earlier col a) (frac : layer_fraction col a H C) :
    (reachable col a H k).card ≤ (2*C)*(reachable col a H (k+1)).card := by
  classical
  apply patch_count (layer col k)
  intro x hx
  let A := univ.filter fun u : layer col k → F =>
    ∀ i,|weightedScore (fun j : layer col k => a x i j.val) u| ≤ H
  let B := univ.filter fun u : layer col k → F => patch (layer col k) x u ∈ reachable col a H (k+1)
  have pair : A.card ≤ 2*B.card := by
    apply paired_count A B flip flip_involution
    intro u hu
    let w := vector (fun i (j : layer col k) => a x i j.val) u
    have inside : w∈scoreBox m H := by
      apply (mem_scoreBox H w).2
      intro i
      have hi := (mem_filter.mp hu).2 i
      rw [←vector_cast (fun i (j : layer col k) => a x i j.val) u i] at hi
      exact_mod_cast hi
    have old : feasible (scoreBox m H) (cumulative col a x k) := (mem_filter.mp hx).2
    rcases signed_update (scoreBox m H) _ w old inside with plus|minus
    · left
      refine mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      rw [update_total col a causal]
      exact plus
    · right
      refine mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      rw [update_total col a causal,vector_flip,←sub_eq_add_neg]
      exact minus
  have sz : 2^(layer col k).card ≤ C*A.card := by
    apply (frac k x).trans
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro u hu
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2⟩
  calc
    _ ≤ C*A.card := sz
    _ ≤ C*(2*B.card) := Nat.mul_le_mul_left _ pair
    _ = _ := by change C*(2*B.card)=(2*C)*B.card; ring

theorem fair_count (col : J → ℕ) (a : (J → F) → Fin m → J → ℤ) (H C : ℕ)
    (causal : earlier col a) (frac : layer_fraction col a H C) (k : ℕ) :
    2^Fintype.card J ≤ (2*C)^k*(reachable col a H k).card := by
  classical
  induction k with
  | zero => simp [reachable,cumulative,zero_feasible,Fintype.card_fun,show Fintype.card F=2 by decide]
  | succ k ih =>
    exact ih.trans ((Nat.mul_le_mul_left _ (fair_step col a H C k causal frac)).trans_eq
      (by rw [pow_succ]; ring))
end Green53FiniteSigningTypes

#print axioms Green53FiniteSigningTypes.reachable
#print axioms Green53FiniteSigningTypes.fair_step
#print axioms Green53FiniteSigningTypes.fair_count
