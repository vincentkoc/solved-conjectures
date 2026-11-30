import Mathlib

/-! # Maximal disjoint families and their incidence bounds -/

open scoped Pointwise

open Finset
namespace Green51SparseFlatMatchings
open scoped Classical
variable {V : Type*} [DecidableEq V]

def separated (P : Finset (Finset V)) : Prop :=
  ∀ e ∈ P, ∀ f ∈ P, e ≠ f → Disjoint e f

theorem maximal_family (U : Finset (Finset V)) :
    ∃ P ⊆ U, separated P ∧ ∀ w ∈ U, w ∈ P ∨ ∃ v ∈ P, ¬Disjoint w v := by
  classical
  let options := U.powerset.filter separated
  have empty : ∅ ∈ options := by simp [options, separated]
  obtain ⟨P, hP, maxP⟩ := options.exists_max_image Finset.card ⟨_, empty⟩
  obtain ⟨sub, sep⟩ := mem_filter.mp hP
  refine ⟨P, mem_powerset.mp sub, sep, ?_⟩
  intro w hw
  by_contra! bad
  have ext : separated (insert w P) := by
    intro e he f hf hne
    rcases mem_insert.mp he with eqe | heP
    · subst e
      rcases mem_insert.mp hf with eqf | hfP
      · exact (hne eqf.symm).elim
      · exact bad.2 f hfP
    · rcases mem_insert.mp hf with eqf | hfP
      · subst f
        exact (bad.2 e heP).symm
      · exact sep e heP f hfP hne
  have adm : insert w P ∈ options := mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset hw (mem_powerset.mp sub)), ext⟩
  have hc := maxP _ adm
  rw [card_insert_of_notMem bad.1] at hc
  omega

theorem hit_bound (E : Finset (Finset V)) (S : Finset V) (b : ℕ)
    (degree_le : ∀ v ∈ S, (E.filter (v ∈ ·)).card ≤ b) :
    (E.filter (fun e => ¬Disjoint e S)).card ≤ S.card * b := by
  classical
  apply (card_le_card (t := S.biUnion fun v => E.filter (v ∈ ·)) ?_).trans
      (card_biUnion_le_card_mul _ _ _ degree_le)
  intro e he
  obtain ⟨he, hd⟩ := mem_filter.mp he
  obtain ⟨v, ve, vs⟩ := not_disjoint_iff.mp hd
  exact mem_biUnion.mpr ⟨v, vs, mem_filter.mpr ⟨he, ve⟩⟩

end Green51SparseFlatMatchings

#print axioms Green51SparseFlatMatchings.separated
#print axioms Green51SparseFlatMatchings.maximal_family
#print axioms Green51SparseFlatMatchings.hit_bound
