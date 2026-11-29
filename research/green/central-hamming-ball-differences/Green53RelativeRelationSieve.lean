import Green53TypicalCoordinateBases
import Green53RelativeCoordinateRank

/-! # Counting exceptional basis tuples after freely including a fixed coordinate block -/

open scoped Pointwise

open Finset Green53BasisHoles
namespace Green53PairedComplements
open scoped Classical

def core_supports {K n : ℕ} (C : Finset (Fin K × Fin n)) (D : ℕ) :
    Finset (Finset (Fin K × Fin n)) :=
  univ.filter fun T => T.Nonempty ∧ (T \ C).card ≤ D

noncomputable def core_failures {K n : ℕ} (C : Finset (Fin K × Fin n)) (D : ℕ) : Finset (Fin K → Frame n) :=
  univ.filter fun b => ¬relative_independence (readings b) C D

theorem core_support_count {K n : ℕ} (C : Finset (Fin K × Fin n)) (D : ℕ) :
    (core_supports C D).card ≤ 2^C.card*((short_supports K n D).card+1) := by
  classical
  let A := insert ∅ (short_supports K n D)
  have bound : (core_supports C D).card ≤ (C.powerset ×ˢ A).card := by
    apply card_le_card_of_injOn (fun T => (T ∩ C,T \ C))
    · intro T hT
      apply mem_product.mpr
      refine ⟨mem_powerset.mpr (inter_subset_right),?_⟩
      by_cases empty : T \ C = ∅
      · simp [A,empty]
      · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,nonempty_iff_ne_empty.mpr empty,(mem_filter.mp hT).2.2⟩)
    · intro S _ T _ eqn
      have left := congrArg Prod.fst eqn
      have right := congrArg Prod.snd eqn
      change S∩C=T∩C at left
      change S\C=T\C at right
      ext j
      by_cases hj : j∈C
      · simpa [hj] using Finset.ext_iff.mp left j
      · simpa [hj] using Finset.ext_iff.mp right j
  rw [card_product,card_powerset] at bound
  exact bound.trans (Nat.mul_le_mul_left _ (card_insert_le ..))

theorem core_trial_count {K n : ℕ} (C : Finset (Fin K × Fin n)) (D : ℕ) :
    (core_failures C D).card * (2^n-1) ≤
       (core_supports C D).card * Fintype.card (Fin K → Frame n) := by
  classical
  let S := core_supports C D
  let A (T : Finset (Fin K × Fin n)) := univ.filter fun b : Fin K → Frame n => ∑ p ∈ T, readings b p = 0
  have sub : core_failures C D ⊆ S.biUnion A := by
    intro b hb
    have fail := (mem_filter.mp hb).2
    simp only [relative_independence,not_forall] at fail
    push_neg at fail
    obtain ⟨T,live,small,eqn⟩ := fail
    exact mem_biUnion.mpr ⟨T,mem_filter.mpr ⟨mem_univ _,live,small⟩,mem_filter.mpr ⟨mem_univ _,eqn⟩⟩
  calc
    _ ≤ (∑ T ∈ S,(A T).card)*(2^n-1) := Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)
    _ = _ := sum_mul ..
    _ ≤ ∑ _T ∈ S, Fintype.card (Fin K → Frame n) := sum_le_sum fun T hT => relation_trial_bound T (mem_filter.mp hT).2.1
    _ = _ := by simp [S]

end Green53PairedComplements

#print axioms Green53PairedComplements.core_supports
#print axioms Green53PairedComplements.core_failures
#print axioms Green53PairedComplements.core_support_count
#print axioms Green53PairedComplements.core_trial_count
