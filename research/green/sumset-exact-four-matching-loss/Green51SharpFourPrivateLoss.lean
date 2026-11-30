import Green51OptimalFourProfiles
import Mathlib.Data.Fin.Tuple.Sort

/-! # Minimum loss for four weight-preserving private parity coordinates -/

open scoped Pointwise

open Finset Green51SixBlocks Green51CircuitMatching Green51MatchingParityExtremum
open scoped BigOperators
namespace Green51ExactFourMatchingLoss

theorem four_private_optimum {β : Type*} [DecidableEq β] (P : Finset β) (sz : P.card=4)
    (Q : Edge → Finset β) (sub : ∀ e,Q e⊆P)
    (grow : ∀ M,IsMatching M → M.card≤(bits Q M).card) :
    12/35 ≤ ∑ z∈P,penalty (edgeMarks Q z) := by
  classical
  let t := (Finset.equivFinOfCardEq sz).symm
  let value (i : Fin 4) := key (encode (edgeMarks Q (t i).val))
  let σ := (Tuple.sort value).trans t
  let u (i : Fin 4) := encode (edgeMarks Q (σ i).val)
  have inc : Monotone (fun i => key (u i)) := Tuple.monotone_sort value
  have lower := (score_profiles (admissible_outputs P σ Q sub grow)
    (inc (by decide : (0:Fin 4)≤1)) (inc (by decide : (1:Fin 4)≤2)) (inc (by decide : (2:Fin 4)≤3))).1
  let w (z : β) := penalty (edgeMarks Q z)
  have reindex : ∑ i : Fin 4,w (σ i).val = ∑ z∈P,w z :=
    (σ.sum_comp (fun z => w z.val)).trans (sum_attach P w)
  change 12/35 ≤ ∑ z∈P,w z
  rw [←reindex]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change 12/35 ≤ w (σ 0).val+(w (σ 1).val+(w (σ 2).val+w (σ 3).val))
  simp only [w,encoded_penalty]
  have rat : (18:ℚ)≤((cost (u 0)).toNat:ℚ)+((cost (u 1)).toNat:ℚ)+
      ((cost (u 2)).toNat:ℚ)+((cost (u 3)).toNat:ℚ) := by exact_mod_cast lower
  dsimp only [u] at rat
  linarith

theorem minimum_private_loss :
    IsLeast {r : ℚ | ∃ Q : Edge → Finset (Fin 4), (∀ M,IsMatching M → M.card≤(bits Q M).card) ∧
      ∑ j : Fin 4,penalty (edgeMarks Q j)=r} (12/35) := by
  refine ⟨⟨assigned (codes 0),(extremal_witnesses 0).2,physical_witness⟩,?_⟩
  rintro _ ⟨Q,grow,rfl⟩
  exact four_private_optimum univ (by decide) Q (fun _ => subset_univ _) grow

end Green51ExactFourMatchingLoss

#print axioms Green51ExactFourMatchingLoss.four_private_optimum
#print axioms Green51ExactFourMatchingLoss.minimum_private_loss
