import Green51GeneratedShearMatrix
import Green51ShiftedFutureTraceWords

/-! # Conditional uniform rank law for the span of sampled shears -/

open scoped Pointwise

open Finset Module Green51FibreBalance Green51SparseOrbitCounts Green51LabelledCoverPaths
open Green51LabelledOmissions Green51BalancedOmissions
open scoped Classical

namespace Green51ShearLibraries

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

theorem matrix_uniform {t : ℕ} (S : Finset (K×K))
    (ind : LinearIndependent F (fun j : S => j.val.1))
    (v : Matrix (Fin t) (Fin S.card) F) :
    event_mean (fun B => shearMatrix S B=v)=1/(Fintype.card (Fin t → Fin S.card → F):ℝ) := by
  let x := Prod.fst ∘ listing S
  have li : LinearIndependent F x := ind.comp (labelEquiv S) (labelEquiv S).injective
  have rk : tupleRank x=S.card := by
    simpa only [tupleRank,Fintype.card_fin] using finrank_span_eq_card li
  have eq (B : Fin t → K) : shiftedBits x (fun _ _ => 0) B = shearMatrix S B := by
    funext j i
    change Algebra.trace F K (B j*(listing S i).1)+0=evaluation S (B j) (labelEquiv S i)
    rw [add_zero,evaluation_apply]
    rfl
  have h := shifted_word_probability x rk (fun _ _ => 0) v
  simp only [eq] at h
  convert h using 1
  congr 1 <;> first | rfl | exact Subsingleton.elim _ _

theorem uniform_columns {t : ℕ} (S : Finset (K×K))
    (ind : LinearIndependent F (fun j : S => j.val.1)) (w : F) :
    event_mean (fun B : Fin t → K => controls S (library B) w)=
      event_mean (fun v : Fin S.card → Fin t → F => LinearIndependent F v) := by
  let equiv : (Fin t → Fin S.card → F) ≃ (Fin S.card → Fin t → F) := Equiv.piComm (fun _ _ => F)
  have law := law_of_constant_fibres (shearMatrix (t:=t) S) (matrix_uniform S ind)
    (fun M => LinearIndependent F (equiv M))
  calc
    _ = event_mean (fun B => LinearIndependent F (equiv (shearMatrix S B))) := by
      apply congrArg event_mean
      funext B
      exact propext (columns_criterion S B w)
    _ = _ := law.trans (event_equivalence equiv (fun u => LinearIndependent F u))

end Green51ShearLibraries

#print axioms Green51ShearLibraries.matrix_uniform
#print axioms Green51ShearLibraries.uniform_columns
