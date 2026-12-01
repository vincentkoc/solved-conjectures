import Green51NormalizedShearLibraries
import Green51RecoverableCubicLabels

/-! # Actual graph corrections from leading-coefficient multiples of a prescribed library -/

open scoped Pointwise

open Finset Green51FibreBalance Green51SparseOrbitCounts Green51LabelledOmissions
open Green51RandomCubicWindow Green51AdaptiveShearRepair Green51RepairCapacity Green51PowerOrbitOptima
open scoped Classical

namespace Green51ShearLibraries

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

noncomputable def physicalLibrary {n : ℕ} (U : Submodule F K) (m e : ℕ) (z : Fin n → K)
    (v : Fin n → Kˣ×K) : Prop :=
  let d := 2^(e+m)-3
  let w := -(Algebra.trace F K 1+1)
  let S := rowLabels (cells K d) w v
  ∀ a : Kˣ,∀ T ⊆ S,∃ b∈U,∀ c : K,afterOne z e v a (b*(a:K)) c=liftCells K d T

theorem physical_iff {m n : ℕ} (hm : 2 ≤ m) (dim : Fintype.card K=2^m) (e : ℕ)
    (z : Fin n → K) (v : Fin n → Kˣ×K) (U : Submodule F K) :
    let d := 2^(e+m)-3
    let w := -(Algebra.trace F K 1+1)
    physicalLibrary U m e z v ↔ controls (rowLabels (cells K d) w v) U w := by
  classical
  let d := 2^(e+m)-3
  let w := -(Algebra.trace F K 1+1)
  let S := rowLabels (cells K d) w v
  have source : S ⊆ cells K d := fun p h => ((row_label_test _ _ _ p).mp h).1
  constructor
  · intro good a T incl
    obtain ⟨b,mem,hb⟩ := good a T incl
    refine ⟨b,mem,?_⟩
    have eq := (one_row_identity hm dim z e v a (b*(a:K)) 0).symm.trans (hb 0)
    have same := equal_of_equal_lifts ((filter_subset _ _).trans source) (incl.trans source) eq
    intro p hp
    have test := iff_of_eq (congrArg (fun R => p∈R) same)
    change p∈S at hp
    change p∈S.filter _ ↔ p∈T at test
    simpa only [mul_div_cancel_right₀ _ a.ne_zero,mem_filter,hp,true_and] using test
  · intro good a T incl
    obtain ⟨b,mem,hb⟩ := good a T incl
    refine ⟨b,mem,fun c => (one_row_identity hm dim z e v a (b*(a:K)) c).trans ?_⟩
    apply congrArg (liftCells K d)
    ext p
    by_cases hp : p∈S
    · change p∈S.filter _ ↔ _
      simpa only [mem_filter,hp,true_and,mul_div_cancel_right₀ _ a.ne_zero] using
        (show (p∈S ∧ Algebra.trace F K ((b*(a:K)/(a:K))*p.1+p.2/(a:K))=w) ↔ p∈T by
          rw [mul_div_cancel_right₀ _ a.ne_zero]
          exact (and_iff_right hp).trans (hb p hp))
    · change p∈S.filter _ ↔ _
      exact iff_of_false (fun h => hp (mem_filter.mp h).1) (fun h => hp (incl h))

end Green51ShearLibraries

#print axioms Green51ShearLibraries.physicalLibrary
#print axioms Green51ShearLibraries.physical_iff
