import Green51AffineReadingForms
import Green51FlatEvaluationSamples

/-! # One sample preserving intersections with every affine flat of bounded codimension -/

open scoped Pointwise

namespace Green51PopularBlockers

open Finset Module
open scoped Classical

theorem thin {n : ℕ} (b : ℕ) (Z : Finset (Fin n → ZMod 2)) :
    ∃ B ⊆ Z, B.card ≤ cost n b ∧
    ∀ S : AffineSubspace (ZMod 2) (Fin n → ZMod 2), n ≤ finrank (ZMod 2) S.direction + b →
      (∀ x ∈ B, x ∉ S) → ∀ x ∈ Z, x ∉ S := by
  obtain ⟨B,sub,size,detect⟩ := sample (reading (n:=n) (b:=b)) Z
  refine ⟨B,sub,?_,?_⟩
  · simpa only [Module.finrank_fintype_fun_eq_card,card_index] using size
  · intro S rank miss
    by_cases emp : S = ⊥
    · subst S
      intro x _
      exact AffineSubspace.notMem_bot _ _ x
    obtain ⟨l,hit⟩ := flat_form S emp rank
    have zeros := detect l (fun x hx => not_ne_iff.mp fun nz => miss x hx ((hit x).mp nz))
    intro x hx here
    exact ((hit x).mpr here) (zeros x hx)

end Green51PopularBlockers

#print axioms Green51PopularBlockers.thin
