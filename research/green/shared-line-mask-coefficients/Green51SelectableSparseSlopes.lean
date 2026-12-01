import Green51LineProjectionPairs

/-! # Selecting line directions with bounded omissions in every coset -/

open scoped Pointwise

open Finset
open scoped Classical BigOperators

namespace Green51LineProjection

variable {H K I : Type*} [AddCommGroup H] [DecidableEq H]
    [Field K] [DecidableEq K] [Fintype K] [Fintype I]

def heavy (D : Finset (H × (K × K))) (t : ℕ) : Finset K :=
  univ.filter fun s => t < collisions D s

theorem heavy_budget (D : Finset (H × (K × K))) (t : ℕ) :
    (heavy D t).card*(t+1) ≤ D.card*D.card-D.card := by
  classical
  calc _ = ∑ _s ∈ heavy D t,(t+1) := by simp [Nat.mul_comm]
       _ ≤ ∑ s ∈ heavy D t,collisions D s :=
         sum_le_sum (fun _ h => mem_filter.mp h |>.2)
       _ ≤ ∑ s : K,collisions D s := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros;omega)
       _ = _ := (total_collisions D).trans (offDiag_card _)

theorem select {D : Finset (H × (K × K))} (zero : 0 ∉ D) (t : ℕ)
    (room : D.card+(heavy D t).card+Fintype.card I ≤ Fintype.card K) :
    ∃ s : I ↪ K,∀ i, (∀ x : K,(0,(x,s i*x)) ∉ D) ∧ ∀ v : H × K,
      let n := (D.filter fun z => project (s i) z=v).card
      n*n-n ≤ t := by
  classical
  let forbidden : Finset K := D.image (fun z => z.2.2/z.2.1) ∪ heavy D t
  have bd : forbidden.card ≤ D.card+(heavy D t).card :=
    (card_union_le _ _).trans (Nat.add_le_add_right card_image_le _)
  have enough : Fintype.card I ≤ Fintype.card ↥(forbiddenᶜ) := by
    rw [Fintype.card_coe,card_compl]
    omega
  obtain ⟨pick⟩ := Function.Embedding.nonempty_of_card_le enough
  let s : I ↪ K := pick.trans (Function.Embedding.subtype _)
  refine ⟨s,fun i => ?_⟩
  have clean : s i ∉ forbidden := mem_compl.mp (pick i).property
  refine ⟨?_,?_⟩
  · intro x hit
    by_cases hx : x=0
    · subst x
      apply zero
      change (0,(0,0)) ∈ D
      simpa using hit
    · apply clean
      apply mem_union_left
      exact mem_image.mpr ⟨_,hit,mul_div_cancel_right₀ _ hx⟩
  · intro v
    have low : collisions D (s i) ≤ t := by
      by_contra! h
      exact clean (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩))
    simpa only [offDiag_card] using (fibre_pairs_le D (s i) v).trans low

end Green51LineProjection

#print axioms Green51LineProjection.heavy_budget
#print axioms Green51LineProjection.select
