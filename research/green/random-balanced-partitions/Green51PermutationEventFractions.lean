import Green51RelabelledCellLaw

/-! # Counting events in a uniformly relabelled partition -/

open scoped Pointwise

open Finset
open scoped Classical
namespace Green51PartitionFailure
variable {α ι : Type*} [DecidableEq α]

noncomputable def perm_fraction (A : Finset α) (P : Equiv.Perm A → Prop) : ℝ :=
  (perm_count A P:ℝ)/Fintype.card (Equiv.Perm A)

theorem fraction_mono (A : Finset α) {P Q : Equiv.Perm A → Prop}
    (inc : ∀ g,P g → Q g) : perm_fraction A P ≤ perm_fraction A Q := by
  unfold perm_fraction
  gcongr
  apply card_le_card
  intro g hg
  exact mem_filter.mpr ⟨mem_univ _,inc g (mem_filter.mp hg).2⟩

theorem fraction_union (A : Finset α) (I : Finset ι) (P : ι → Equiv.Perm A → Prop) :
    perm_fraction A (fun g => ∃ i∈I,P i g) ≤ ∑ i∈I,perm_fraction A (P i) := by
  classical
  let E (i : ι) := (univ:Finset (Equiv.Perm A)).filter (P i)
  have eq' : perm_count A (fun g => ∃ i∈I,P i g)=(I.biUnion E).card := by
    unfold perm_count
    congr 1
    ext g
    simp [E]
  have bound := card_biUnion_le (s:=I) (t:=E)
  unfold perm_fraction
  rw [eq',←sum_div]
  gcongr
  exact_mod_cast bound

theorem fraction_cell (A : Finset α) (C : Finset A) (R : Finset α → Prop) :
    perm_fraction A (fun g => R (relabel_cell A g C)) =
    ((A.powersetCard C.card).filter R).card/(A.card.choose C.card:ℝ) := by
  classical
  have sz : C.card≤A.card := by simpa using card_le_univ C
  have den : 0<(A.card.choose C.card:ℝ) := by exact_mod_cast Nat.choose_pos sz
  unfold perm_fraction
  apply (div_eq_div_iff (by exact_mod_cast Fintype.card_ne_zero (α:=Equiv.Perm A)) den.ne').mpr
  have eq' := congrArg (fun k : ℕ => (k:ℝ)) (perm_count_cell A C R)
  push_cast at eq'
  simpa only [mul_comm] using eq'

end Green51PartitionFailure

#print axioms Green51PartitionFailure.perm_fraction
#print axioms Green51PartitionFailure.fraction_mono
#print axioms Green51PartitionFailure.fraction_union
#print axioms Green51PartitionFailure.fraction_cell
