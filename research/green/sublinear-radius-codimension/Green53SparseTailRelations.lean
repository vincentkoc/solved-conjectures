import Green53MinimalWordCoordinates

/-! # Maximal column sets without short binary dependencies -/

open scoped Pointwise

open Finset Green53BasisHoles
namespace Green53SyndromeRelationSampling
open scoped Classical
local notation "F" => ZMod 2

def tail_independent {n l : ℕ} (Y : Fin n→Cube l) (m : ℕ) (J : Finset (Fin n)) : Prop :=
  ∀ U⊆J,U.card≤ m → ∑ j∈U,Y j=0 → U=∅

theorem maximal_tail_set {n l : ℕ} (Y : Fin n→Cube l) (m : ℕ) :
    ∃ J : Finset (Fin n),tail_independent Y m J ∧
      ∀ j∉J,∃ U⊆J,U.card+1≤ m ∧ Y j+∑ h∈U,Y h=0 := by
  classical
  let pool := univ.filter (tail_independent Y m)
  have start : ∅∈pool := mem_filter.mpr ⟨mem_univ _,fun U h _ _ => subset_empty.mp h⟩
  obtain ⟨J,hJ,big⟩ := exists_max_image pool card ⟨∅,start⟩
  have independent := (mem_filter.mp hJ).2
  refine ⟨J,independent,?_⟩
  intro j hj
  have no : ¬tail_independent Y m (insert j J) := by
    intro ok
    have ge := big _ (mem_filter.mpr ⟨mem_univ _,ok⟩)
    rw [card_insert_of_notMem hj] at ge
    omega
  unfold tail_independent at no
  push_neg at no
  obtain ⟨S,sub,len,zero,nonempty⟩ := no
  have hit : j∈S := by
    by_contra h
    have sj : S⊆J := fun i hi => (mem_insert.mp (sub hi)).resolve_left (fun eqn => h (eqn ▸ hi))
    exact nonempty.ne_empty (independent S sj len zero)
  refine ⟨S.erase j,?_,?_,?_⟩
  · intro i hi
    exact (mem_insert.mp (sub (mem_of_mem_erase hi))).resolve_left (ne_of_mem_erase hi)
  · have card := card_erase_add_one hit
    omega
  · rw [add_sum_erase S Y hit]; exact zero

end Green53SyndromeRelationSampling

#print axioms Green53SyndromeRelationSampling.tail_independent
#print axioms Green53SyndromeRelationSampling.maximal_tail_set
