import Green51BatchedSlopeRepairs

/-! # Contracting the uncovered part of a family of parallel lines -/

open scoped Pointwise

open Finset
open scoped Classical Pointwise

namespace Green51SharedLines

variable {Q K : Type*} [AddCommGroup Q] [DecidableEq Q] [Fintype Q]
    [Field K] [DecidableEq K] [Fintype K] [CharP K 2]

theorem contract_rows {A B : Finset K} (full : A+B=univ) (Y : Finset Q)
    (D T Z : Finset (Q × K)) (two : ∀ h : Q,h+h=0) (cleanD : ∀ d ∈ D,d.1≠0)
    (safe : Disjoint (T+T) D) (target : ∀ z ∈ Z,z.1 ∈ Y) {k : ℕ} (kp : 0 < k)
    (phase : ∀ z ∈ Z,(forbiddenMoves full D z.1 z.2).card*(2*k) ≤ Fintype.card (Kˣ × (Q → K)))
    (shift : 2*D.card*T.card*(2*k) ≤ Fintype.card (Q × K)) :
    ∃ C : Finset (Q × K),T ⊆ C ∧ C.card ≤ T.card+(A.card+Y.card*B.card) ∧
      Disjoint (C+C) D ∧ (Z.filter fun z => z ∉ C+C).card*k ≤ Z.card := by
  classical
  have positive : 0 < 2*k := by omega
  obtain ⟨m,mscore⟩ := pick_few Z (fun z => forbiddenMoves full D z.1 z.2) positive phase
  let outside (z : Q × K) := externalMoves D T (leftLabel full z.1 z.2 m) (rightLabel full z.1 z.2 m)
  have cap : ∀ z ∈ Z,(outside z).card*(2*k) ≤ Fintype.card (Q × K) :=
    fun z _ => (Nat.mul_le_mul_right _ (external_budget D T _ _)).trans shift
  obtain ⟨g,gscore⟩ := pick_few Z outside positive cap
  let P := rowBank Y A B (m.1 : K) m.2
  let C := extend D T P g
  let F := Z.filter fun z => m ∈ forbiddenMoves full D z.1 z.2
  let E := Z.filter fun z => g ∈ outside z
  let M := Z.filter fun z => z ∉ C+C
  have sub : M ⊆ F ∪ E := by
    rintro ⟨j,x⟩ hz
    obtain ⟨mem,miss⟩ := mem_filter.mp hz
    by_cases first : m ∈ forbiddenMoves full D j x
    · exact mem_union_left _ (mem_filter.mpr ⟨mem,first⟩)
    by_cases second : g ∈ outside (j,x)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem,second⟩)
    exact False.elim (miss (rooted_cover full D T two cleanD (target _ mem) x m g first second))
  have pair (v : Q × K) : v+v=0 := Prod.ext (two _) (CharTwo.add_self_eq_zero _)
  obtain ⟨inc,sz,sc⟩ := safe_extension pair D T P g safe
  refine ⟨C,inc,sz.trans (Nat.add_le_add_left (bank_card Y A B (m.1 : K) m.2) _),sc,?_⟩
  have count : M.card ≤ F.card+E.card := (card_le_card sub).trans (card_union_le _ _)
  change F.card*(2*k) ≤ Z.card at mscore
  change E.card*(2*k) ≤ Z.card at gscore
  change M.card*k ≤ Z.card
  nlinarith only [Nat.mul_le_mul_right k count,mscore,gscore]

end Green51SharedLines

#print axioms Green51SharedLines.contract_rows
