import Green51CutBudgetRounding
import Green51AllGirthTargets

/-! # Exact worst cut capacity at every odd girth and integral budget -/

namespace Green51CutCapacity
open Finset Green51GirthFrame Green53ParityThreshold Green51SharedRow
open scoped Classical

theorem extremal {g:ℕ} (low:3≤g) (odd:Odd g) : ∃ m a:ℕ,
    (directions m a).card=Green51Nullity.rank (directions m a)+4 ∧
    ShortestOddCircuit (directions m a) (witness m a) ∧ (witness m a).card=g ∧
    ∀ b k:ℕ,Feasible (directions m a) b k ↔ k≤capacity g b := by
  let m := g/3-1
  let a := g%3
  have len : g=3*(m+1)+a := by dsimp [m,a];omega
  have short : a≤2 := by dsimp [a];omega
  have par : Odd (m+1+a) := by rw [Nat.odd_iff] at odd ⊢;omega
  have shortest := shortest_witness m a par
  have size := exact_nullity m a
  have card := (witness_size m a).trans len.symm
  refine ⟨m,a,size,shortest,card,fun b k => ⟨?_,fun le => feasible_of_linear shortest size.le (card.symm ▸ le)⟩⟩
  rintro ⟨w,miss⟩
  have each (x) (j:Labels m a) : misses (w (x+value m a j)) (w x)≤b := by
    apply miss
    exact mem_map.mpr ⟨j,mem_univ _,rfl⟩
  apply cut_rounding g b k (m+1) a len short odd
  · simpa using cut_bound m a b par w (fun x j => by rw [Green51OddWordPaths.one_errors];exact each x j)
  · intro ne
    have p := cut_bound m a b par (fun x => withParity (w x)) (fun x j => by
      rw [Green51OddWordPaths.one_errors]
      exact append_budget _ _ (each x j) (by simpa using ne))
    simpa [Fintype.card_option] using p
end Green51CutCapacity

#print axioms Green51CutCapacity.extremal
