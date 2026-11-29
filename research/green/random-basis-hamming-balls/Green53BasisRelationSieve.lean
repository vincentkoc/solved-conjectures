import Green53SingleRelationTrials
import Green53ShortBasisRelations

/-! # The exceptional fraction of basis tuples with a short coordinate relation -/

open scoped Pointwise

open Finset
namespace Green53BasisHoles
open scoped Classical

def short_supports (K n D : ℕ) : Finset (Finset (Fin K × Fin n)) :=
  univ.filter fun T => T.Nonempty ∧ T.card ≤ D

noncomputable def exceptional_frames (K n D : ℕ) : Finset (Fin K → Frame n) :=
  univ.filter fun b => ¬short_relation_free (readings b) D

theorem basis_sieve (K n D : ℕ) :
    (exceptional_frames K n D).card * (2^n-1) ≤
      (short_supports K n D).card * Fintype.card (Fin K → Frame n) := by
  classical
  let R (T : Finset (Fin K × Fin n)) := univ.filter fun b : Fin K → Frame n => ∑ z ∈ T, readings b z=0
  let S := short_supports K n D
  have sub : exceptional_frames K n D ⊆ S.biUnion R := by
    intro b h
    have fail := (mem_filter.mp h).2
    change ¬(∀ T : Finset (Fin K × Fin n), T.Nonempty → T.card ≤ D → ∑ z ∈ T, readings b z≠0) at fail
    push_neg at fail
    obtain ⟨T,live,size,zero⟩ := fail
    exact mem_biUnion.mpr ⟨T,mem_filter.mpr ⟨mem_univ _,live,size⟩,mem_filter.mpr ⟨mem_univ _,zero⟩⟩
  calc
    _ ≤ (∑ T ∈ S, (R T).card) * (2^n-1) :=
      Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)
    _ = _ := sum_mul ..
    _ ≤ ∑ _T ∈ S, Fintype.card (Fin K → Frame n) := by
      exact sum_le_sum fun T hT => relation_trial_bound T (mem_filter.mp hT).2.1
    _ = _ := by simp [S]

theorem good_frame_readings {K n D : ℕ} {b : Fin K → Frame n} (good : b ∉ exceptional_frames K n D) :
    independent_readings (readings b) D := by
  apply sparse_onto
  by_contra h
  exact good (mem_filter.mpr ⟨mem_univ _,h⟩)

end Green53BasisHoles

#print axioms Green53BasisHoles.short_supports
#print axioms Green53BasisHoles.exceptional_frames
#print axioms Green53BasisHoles.basis_sieve
#print axioms Green53BasisHoles.good_frame_readings
