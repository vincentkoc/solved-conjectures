import Green51StarDeletionBudget
import Green51IntersectingLayerDoubles

/-! # Dense roots for the complement of an affine basis -/

open scoped Pointwise

open Finset Green53ParityThreshold Green51TopLayers Green50Sharp
open scoped Classical Pointwise BigOperators
namespace Green51ShellCompletions

theorem root_count {n k : ℕ} (hk : 0 < k) (C : Finset (Finset (Fin n))) (pure : ∀ S ∈ C,S.card = k) :
    (root n k C).card = (ball n (k - 1)).card + C.card := by
  classical
  let e := supportEquiv n
  let extra := C.map e.symm.toEmbedding
  have extra_mem {x : 𝔽₂ n} : x ∈ extra ↔ supp x ∈ C := by
    change x ∈ C.map e.symm.toEmbedding ↔ e x ∈ C
    rw [mem_map_equiv];rfl
  have same : root n k C = ball n (k - 1) ∪ extra := by
    ext x
    rw [root_mem,mem_union,extra_mem]
    change ((supp x).card < k ∨ supp x ∈ C) ↔ ((x ∈ ball n (k - 1)) ∨ supp x ∈ C)
    have eq : (supp x).card < k ↔ x ∈ ball n (k - 1) := by
      simp only [ball,mem_filter,mem_univ,true_and]
      exact Nat.lt_iff_le_pred hk
    rw [eq]
  have dis : Disjoint (ball n (k - 1)) extra := by
    apply disjoint_left.mpr
    intro x h1 h2
    have a : (supp x).card ≤ k - 1 := (mem_filter.mp h1).2
    have b := pure _ (extra_mem.mp h2)
    omega
  rw [same,card_union_of_disjoint dis,card_map]

theorem odd_shell (k : ℕ) (hk : 4 ≤ k) :
    ∃ A : Finset (𝔽₂ (2 * k + 1)), A + A = ball (2 * k + 1) (2 * k - 1) ∧
      2 ^ (2 * k) ≤ A.card + (2 * k).choose k + 3 * k := by
  classical
  let n := 2 * k + 1
  let e : Fin n := ⟨0,by dsimp [n];omega⟩
  have dim : Fintype.card (Fin n) = 2 * k + 1 := Fintype.card_fin _
  obtain ⟨E,few,pure,absent,meet,escape⟩ := three_blocks dim hk e
  obtain ⟨uniform,hits,omits⟩ := star_properties dim hk e E few pure absent meet escape
  let C := repaired k e E
  refine ⟨root n k C,(complete_iff (n := n) rfl (by omega) C uniform).mpr ⟨hits,omits⟩,?_⟩
  have cost := (star_cost dim (by omega) e E pure absent).trans (Nat.add_le_add_left (Nat.mul_le_mul_right k few) _)
  have count := root_count (n := n) (by omega : 0 < k) C uniform
  rw [Green50HammingDensity.ball_count,show k - 1 + 1 = k by omega] at count
  have s := Nat.sum_range_choose_halfway k
  rw [sum_range_succ] at s
  have pas : (2 * k + 1).choose k = (2 * k).choose (k - 1) + (2 * k).choose k := by
    rcases k with _ | k
    · omega
    · exact Nat.choose_succ_succ _ _
  rw [pas,show (4 : ℕ) = 2 ^ 2 by decide,←pow_mul] at s
  change (2 * k).choose (k - 1) ≤ C.card + 3 * k at cost
  change 2 ^ (2 * k) ≤ (root n k C).card + (2 * k).choose k + 3 * k
  dsimp only [n] at count ⊢
  omega

end Green51ShellCompletions

#print axioms Green51ShellCompletions.root_count
#print axioms Green51ShellCompletions.odd_shell
