import Green51FourVertexStarStep
import Green51EqualEdgeDiscount

/-! # A finite bound with additive error for binary odd boundaries -/

open scoped Pointwise

open Finset Module Green53ParityThreshold
open scoped BigOperators Classical
namespace Green51BoundaryRank

variable {V : Type*} [DecidableEq V] {n : ℕ}

theorem small_budget (Q : V → V → Word n) (T : Finset V) (U : Submodule F (Word n)) {a : ℕ}
    (ctrl : Allows Q T U a) (small : T.card≤3) :
    2*T.card+3*Module.finrank F U≤3*n+4*a+3 := by
  have dim : Module.finrank F U≤ n := by simpa [Word] using U.finrank_le
  by_cases proper : Module.finrank F U< n
  · omega
  by_cases few : T.card≤1
  · omega
  have full : U=⊤ := Submodule.eq_top_of_finrank_eq (by
    simpa [Word] using (show Module.finrank F U=n by omega))
  obtain ⟨i,j,it,jt,ij⟩ := one_lt_card_iff.mp (show 1< T.card by omega)
  have cap := ctrl _ (insert_subset it (singleton_subset_iff.mpr jt)) _ (show Q i j∈U by rw [full];exact Submodule.mem_top)
    _ (Reaches.edge (Q:=Q) i j ij)
  rw [card_pair ij] at cap
  omega

theorem sharp_slack_budget (Q : V → V → Word n) (sym : ∀ i j,Q i j=Q j i)
    (T : Finset V) (U : Submodule F (Word n)) (a : ℕ) (ctrl : Allows Q T U a) :
    2*T.card+3*Module.finrank F U≤3*n+4*a+3 := by
  classical
  induction h : T.card using Nat.strong_induction_on generalizing T U a with
  | h w ih =>
    by_cases little : w≤3
    · simpa only [h] using small_budget Q T U ctrl (by omega)
    · rcases path_step Q sym T U (by omega) with ⟨k,kpos,B,bt,bc,z,zu,r⟩|⟨c,ct,I,S,it,ic,dim,rep⟩
      · obtain ⟨enough,next⟩ := discount_remove Q T B U ctrl bt bc zu r
        have sz := card_sdiff_add_card_eq_card bt
        have bound := ih (T\B).card (by omega) (T\B) U (a-k) next rfl
        omega
      · have ci : c∉I := fun hc => (mem_erase.mp (it hc)).1 rfl
        have sub : insert c I⊆T := insert_subset ct (it.trans (erase_subset _ _))
        have sz := card_sdiff_add_card_eq_card sub
        rw [card_insert_of_notMem ci] at sz
        have bound := ih (T\insert c I).card (by omega) (T\insert c I) S a (allows_remove Q T I c U S ctrl ct it rep) rfl
        omega

end Green51BoundaryRank

#print axioms Green51BoundaryRank.small_budget
#print axioms Green51BoundaryRank.sharp_slack_budget
