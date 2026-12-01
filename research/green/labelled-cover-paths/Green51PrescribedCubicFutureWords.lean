import Green51ShiftedFutureTraceWords
import Green51FutureEventDistributions
import Green51SurvivingLabelEnumeration
import Green51SubsetLawTransport

/-! # Fair future trace words with prescribed nonzero cubic coefficients -/

open scoped Pointwise

open Finset Green51FibreBalance Green51SparseOrbitCounts Green51BalancedOmissions Green51LabelledOmissions
open scoped Classical

namespace Green51LabelledCoverPaths

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

noncomputable def futureWord {L : ℕ} (S : Finset (K×K)) (a : Fin L → Kˣ) (b : Fin L → K)
    (j : Fin L) (i : Fin S.card) : F :=
  Algebra.trace F K ((b j/(a j:K))*(listing S i).1+(listing S i).2/(a j:K))

noncomputable def normalizeShears {L : ℕ} (a : Fin L → Kˣ) : (Fin L → K) ≃ (Fin L → K) where
  toFun b j := b j/(a j:K)
  invFun b j := b j*(a j:K)
  left_inv b := by funext j;exact div_mul_cancel₀ _ (a j).ne_zero
  right_inv b := by funext j;exact mul_div_cancel_right₀ _ (a j).ne_zero

theorem future_word_uniform {L : ℕ} (H : Finset K) (S : Finset (K×K)) (sub : S ⊆ H ×ˢ univ)
    (good : ¬weakProjection H univ S) (a : Fin L → Kˣ)
    (P : (Fin L → Fin S.card → F) → Prop) :
    event_mean (fun b => P (futureWord S a b))=event_mean P := by
  let s := Prod.fst ∘ listing S
  let c := fun (j : Fin L) (i : Fin S.card) => Algebra.trace F K ((listing S i).2/(a j:K))
  have eq (b : Fin L → K) : futureWord S a b=shiftedBits s c (normalizeShears a b) := by
    funext j i
    simp [futureWord,shiftedBits,s,c,normalizeShears,map_add]
  simp_rw [eq]
  rw [event_equivalence (normalizeShears a) (fun u => P (shiftedBits s c u))]
  exact law_of_constant_fibres _ (shifted_word_probability s (listing_rank H univ S sub good) c) P

end Green51LabelledCoverPaths

#print axioms Green51LabelledCoverPaths.futureWord
#print axioms Green51LabelledCoverPaths.normalizeShears
#print axioms Green51LabelledCoverPaths.future_word_uniform
