import Green51OffFibrePhaseCounts
import Green51MatchedFibrePhaseCounts

/-! # An obstruction count for a prescribed permitted target -/

open scoped Pointwise

open Finset
open scoped Classical Pointwise

namespace Green51SharedLines

variable {Q K : Type*} [AddCommGroup Q] [DecidableEq Q] [Fintype Q]
    [Field K] [DecidableEq K] [Fintype K] [CharP K 2]

noncomputable def forbiddenMoves {A B : Finset K} (full : A+B=univ) (D : Finset (Q × K))
    (j : Q) (x : K) : Finset (Kˣ × (Q → K)) :=
  ((D.biUnion (leftMoves full j x)) ∪ (D.biUnion (rightMoves full j x))) ∪
    ((D.filter fun d => d.1=j).biUnion fun d => matchedMoves A B (x+d.2))

theorem forbidden_budget {A B : Finset K} (full : A+B=univ) (D : Finset (Q × K))
    (safe : ∀ d ∈ D,d.1≠0) {j : Q} {x : K} (allow : (j,x) ∉ D) :
    (forbiddenMoves full D j x).card*Fintype.card K ≤
      2*D.card*(Fintype.card Kˣ*(B.card*Fintype.card (Q → K)))+
      (D.filter fun d => d.1=j).card*(((A-A).card+(B-B).card)*Fintype.card (Q → K))*Fintype.card K := by
  classical
  let L := D.biUnion (leftMoves full j x)
  let R := D.biUnion (rightMoves full j x)
  let H := D.filter fun d => d.1=j
  let M := H.biUnion fun d => matchedMoves (Q := Q) A B (x+d.2)
  let q := Fintype.card K
  let h := Fintype.card Kˣ*(B.card*Fintype.card (Q → K))
  have l : L.card*q ≤ D.card*h := union_budget _ _ _ _ fun d _ => left_move_budget full j x d
  have r : R.card*q ≤ D.card*h := union_budget _ _ _ _ fun d hd => right_move_budget full j x d (safe d hd)
  have cap : M.card ≤ H.card*(((A-A).card+(B-B).card)*Fintype.card (Q → K)) := by
    apply (card_biUnion_le).trans
    calc _ ≤ ∑ _d ∈ H,(((A-A).card+(B-B).card)*Fintype.card (Q → K)) := by
              apply sum_le_sum
              rintro ⟨v,y⟩ hv
              obtain ⟨hd,eq⟩ := mem_filter.mp hv
              change v=j at eq
              subst v
              apply matched_budget
              intro bad
              have same : x=y := add_right_cancel (bad.trans (CharTwo.add_self_eq_zero y).symm)
              exact allow (same.symm ▸ hd)
         _ = _ := by simp
  have all : (forbiddenMoves full D j x).card ≤ L.card+R.card+M.card :=
    (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  have scaled := Nat.mul_le_mul_right q all
  simp only [Nat.add_mul] at scaled
  exact scaled.trans (by
    have last := Nat.mul_le_mul_right q cap
    change _ ≤ 2*D.card*h+H.card*_*q
    rw [Nat.mul_assoc 2]
    omega)

theorem clear_coordinates {A B : Finset K} (full : A+B=univ) (Y : Finset Q)
    (D : Finset (Q × K)) (two : ∀ v : Q,v+v=0) (safe : ∀ d ∈ D,d.1≠0)
    (j : Q) (x : K) (m : Kˣ × (Q → K)) (clean : m ∉ forbiddenMoves full D j x) :
    let u := leftValue full m.1 (m.2 j) x
    let v := x-u
    ∀ d ∈ D,(d.1,u+d.2) ∉ rowBank Y A B (m.1 : K) m.2 ∧
      (j+d.1,v+d.2) ∉ rowBank Y A B (m.1 : K) m.2 := by
  classical
  let u := leftValue full m.1 (m.2 j) x
  let v := x-u
  have pair : u+v=x := by dsimp [v];abel
  change ∀ d ∈ D,(d.1,u+d.2) ∉ rowBank Y A B (m.1 : K) m.2 ∧
    (j+d.1,v+d.2) ∉ rowBank Y A B (m.1 : K) m.2
  intro d hd
  have l : m ∉ leftMoves full j x d := fun h => clean (mem_union_left _
    (mem_union_left _ (mem_biUnion.mpr ⟨d,hd,h⟩)))
  have r : m ∉ rightMoves full j x d := fun h => clean (mem_union_left _
    (mem_union_right _ (mem_biUnion.mpr ⟨d,hd,h⟩)))
  have merge (eq : j=d.1) : m ∉ matchedMoves A B (x+d.2) := fun h => clean
    (mem_union_right _ (mem_biUnion.mpr ⟨d,mem_filter.mpr ⟨hd,eq.symm⟩,h⟩))
  constructor
  · intro hit
    rcases shared_hit (safe d hd) pair (right_data full m.1 (m.2 j) x) hit with
      ⟨eq,b,hb,value⟩|⟨ne,offset⟩
    · exact merge eq (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,b,mem_union_right _ hb,value⟩,mem_univ _⟩)
    · apply l
      rw [leftMoves,if_neg ne]
      exact mem_filter.mpr ⟨mem_univ _,offset⟩
  · intro hit
    rcases private_hit two pair (left_data full m.1 (m.2 j) x) hit with ⟨eq,b,hb,value⟩|offset
    · exact merge eq (mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,b,mem_union_left _ hb,value⟩,mem_univ _⟩)
    · exact r (mem_filter.mpr ⟨mem_univ _,offset⟩)

end Green51SharedLines

#print axioms Green51SharedLines.forbidden_budget
#print axioms Green51SharedLines.clear_coordinates
