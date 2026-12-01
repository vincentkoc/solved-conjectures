import Green51ShortErasureCapacities
import Green51ShearErasureTransition

/-! # Existence of shear lists for arbitrary prescribed survivors -/

open scoped Pointwise

open Finset Green51FibreBalance Green51SparseOrbitCounts Green51BalancedOmissions
open Green51LabelledOmissions Green51LabelledCoverPaths Green51ShearLibraries Green51ShearErasureCodes
open Green51RandomCubicWindow Green51RepairCapacity Green51AdaptiveShearRepair
open scoped Classical

namespace Green51ShortErasureBudgets

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra F K]

theorem matrix_onto {n : ℕ} (S : Finset (K×K)) (ind : LinearIndependent F (fun j : S => j.val.1)) :
    Function.Surjective (shearMatrix (t:=n) S) := by
  classical
  intro A
  by_contra! miss
  have h := matrix_uniform S ind A
  rw [event_card] at h
  have empty : sampleCount (fun B : Fin n → K => shearMatrix S B=A)=0 := by
    simp [sampleCount,miss]
  rw [empty,Nat.cast_zero,zero_div] at h
  have pos : 0 < 1/(Fintype.card (Fin n → Fin S.card → F):ℝ) := by positivity
  linarith

def realizes {l : ℕ} (m e n d : ℕ) (z : Fin l → K) (v : Fin l → Kˣ×K) : Prop :=
  ∃ B : Fin n → K, ∀ D : Finset (Fin n), D.card≤d → physicalLibrary (library (erase B D)) m e z v

theorem field_feasible {m l : ℕ} (hm : 2 ≤ m) (dim : Fintype.card K=2^m)
    (e n d : ℕ) (z : Fin l → K) (v : Fin l → Kˣ×K) :
    let S := survivorLabels m e v
    realizes m e n d z v ↔ LinearIndependent F (fun j : S => j.val.1) ∧ feasible n S.card d := by
  dsimp only
  let S := survivorLabels m e v
  constructor
  · rintro ⟨B,good⟩
    have free := good ∅ (Nat.zero_le d)
    have sh : shatters m e z v := by
      intro a T sub
      obtain ⟨b,_,repair⟩ := free a T sub
      exact ⟨b*(a:K),repair⟩
    refine ⟨(shatters_iff_independent hm dim z e v).mp sh,shearMatrix S B,?_⟩
    exact (physical_distance hm dim e z v B d).mp good
  · rintro ⟨ind,B,good⟩
    obtain ⟨raw,eq⟩ := matrix_onto S ind B
    refine ⟨raw,(physical_distance hm dim e z v raw d).mpr ?_⟩
    change codeDistanceAbove (shearMatrix S raw) d
    rwa [eq]

end Green51ShortErasureBudgets

#print axioms Green51ShortErasureBudgets.matrix_onto
#print axioms Green51ShortErasureBudgets.realizes
#print axioms Green51ShortErasureBudgets.field_feasible
