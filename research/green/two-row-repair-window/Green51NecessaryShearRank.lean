import Green51RecoverableCubicLabels
import Green51PairedFibreCapacity

/-! # Linear independence forced by the physical one-row correction -/

open scoped Pointwise

open Finset Green51FibreBalance Green51SparseOrbitCounts Green51PowerOrbitOptima Green51RandomCubicWindow
open Green51AdaptiveShearRepair Green51LabelledOmissions
open scoped Classical

namespace Green51RepairCapacity

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

theorem independent_of_label_choices (S : Finset (K×K)) (w : F)
    (choices : ∀ T ⊆ S,∃ b : K,∀ p∈S,(Algebra.trace F K (b*p.1+p.2)=w ↔ p∈T)) :
    LinearIndependent F (fun j : S => j.val.1) := by
  classical
  apply coordinate_separation
  obtain ⟨b₀,h₀⟩ := choices S (Subset.rfl)
  intro i
  obtain ⟨b,h⟩ := choices (S.erase i.val) (erase_subset _ _)
  let l : K →ₗ[F] F := Algebra.traceForm F K (b-b₀)
  refine ⟨l,?_⟩
  intro j
  have delta : l j.val.1=Algebra.trace F K (b*j.val.1+j.val.2)-w := by
    rw [←(h₀ j.val j.property).mpr j.property,←map_sub]
    change Algebra.trace F K ((b-b₀)*j.val.1)=_
    congr 1
    ring
  by_cases eq : j=i
  · subst j
    rw [if_pos rfl,delta]
    apply ((show ∀ a : F,a=0 ∨ a=1 from by decide) _).resolve_left
    intro zero
    exact (notMem_erase i.val S) ((h _ i.property).mp (sub_eq_zero.mp zero))
  · have distinct : j.val≠i.val := fun same => eq (Subtype.ext same)
    rw [if_neg eq,delta,(h _ j.property).mpr (mem_erase.mpr ⟨distinct,j.property⟩),sub_self]

theorem necessary_rank {m n : ℕ} (hm : 2 ≤ m) (dim : Fintype.card K=2^m)
    (z : Fin n → K) (e : ℕ) (v : Fin n → Kˣ×K) (shatter : shatters m e z v) :
    let S := rowLabels (cells K (2^(e+m)-3)) (-(Algebra.trace F K 1+1)) v
    LinearIndependent F (fun j : S => j.val.1) :=
  independent_of_label_choices _ _ (label_choice_of_shatters hm dim z e v shatter)

end Green51RepairCapacity

#print axioms Green51RepairCapacity.independent_of_label_choices
#print axioms Green51RepairCapacity.necessary_rank
