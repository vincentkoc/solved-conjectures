import Green51FourMatchingReadout
import Green51FourParityCode
import Green51PrivateMatchingBalance
import Mathlib.Data.Fin.Tuple.Sort

/-! # Private expansion imposes a positive four-coordinate parity penalty -/

open scoped Pointwise

open Finset Green51SixBlocks Green51PartialMatchings Green51CircuitMatching
open scoped BigOperators Classical
namespace Green51MatchingParityExtremum

theorem four_private_penalty {β : Type*} [DecidableEq β] (P : Finset β) (p : P.card=4)
    (Q : Edge → Finset β) (sub : ∀ e, Q e ⊆ P) (expand : ∀ M, IsMatching M → M.card≤(bits Q M).card) :
    2/15 ≤ ∑ z∈P,penalty (edgeMarks Q z) := by
  classical
  let t := (Finset.equivFinOfCardEq p).symm
  let score (i : Fin 4) := (cost (encode (edgeMarks Q (t i).val))).toNat
  let σ := (Tuple.sort score).trans t
  let u (i : Fin 4) := encode (edgeMarks Q (σ i).val)
  have inc : Monotone (fun i => (cost (u i)).toNat) := Tuple.monotone_sort score
  have gap := sorted_four_gap (u 0) (u 1) (u 2) (u 3) (admissible_outputs P σ Q sub expand)
    (inc (by decide : (0:Fin 4)≤1)) (inc (by decide : (1:Fin 4)≤2)) (inc (by decide : (2:Fin 4)≤3))
  let w (z : β) := penalty (edgeMarks Q z)
  have reindex : ∑ i : Fin 4, w (σ i).val = ∑ z∈P,w z :=
    (σ.sum_comp (fun z => w z.val)).trans (sum_attach P w)
  change 2/15≤∑ z∈P,w z
  rw [←reindex]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change 2/15≤ w (σ 0).val+(w (σ 1).val+(w (σ 2).val+w (σ 3).val))
  simp only [w,encoded_penalty]
  have rat : (7:ℚ) ≤ ((cost (u 0)).toNat:ℚ)+((cost (u 1)).toNat:ℚ)+
    ((cost (u 2)).toNat:ℚ)+((cost (u 3)).toNat:ℚ) := by exact_mod_cast gap
  dsimp only [u] at rat
  linarith

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq β]
theorem support_balance (Z : Finset β) (Q : ι → Edge → Finset β) (sub : ∀ b e, Q b e ⊆ Z)
    (grow : Expands Q) : 26*(Fintype.card ι:ℚ)+2/3*(∑ b,privateCost Z Q b)≤8*(Z.card:ℚ) := by
  apply matching_balance Z Q sub grow
  intro b p expand
  let P := exclusive Z Q b
  let L (e : Edge) := Q b e ∩ P
  have eq (z : β) (hz : z∈P) : edgeMarks L z = marked Q b z := by
    ext e
    simp [edgeMarks,marked,L,hz]
  calc
    (2:ℚ)/15 ≤ ∑ z∈P,penalty (edgeMarks L z) :=
      four_private_penalty P p L (fun _ => inter_subset_right) expand
    _ = _ := sum_congr rfl (fun z hz => congrArg penalty (eq z hz))

theorem support_bound (Z : Finset β) (Q : ι → Edge → Finset β) (sub : ∀ b e, Q b e ⊆ Z)
    (grow : Expands Q) : 13*Fintype.card ι ≤ 4*Z.card := by
  have nonneg : 0≤∑ b,privateCost Z Q b :=
    sum_nonneg (fun b _ => sum_nonneg (fun _ _ => penalty_nonneg _))
  exact_mod_cast (show 13*(Fintype.card ι:ℚ)≤4*(Z.card:ℚ) by linarith [support_balance Z Q sub grow])

end Green51MatchingParityExtremum

#print axioms Green51MatchingParityExtremum.four_private_penalty
#print axioms Green51MatchingParityExtremum.support_balance
#print axioms Green51MatchingParityExtremum.support_bound
