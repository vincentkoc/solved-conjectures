import Green16ZhaoDistinctTotals

/-! # An unconditional finite upper bound for the literal Zhao maximum -/

namespace Green16ZhaoMaximumCount

open Finset Green16 Green16ZhaoDistinctTotals Green16DifferenceFibreCubes

theorem image_bound {N : ℕ} {S : Finset ℕ} (inside : S⊆Icc 1 N) :
    (values S).card≤6*N-5 := by
  have sub : values S⊆Icc 6 (6*N) := by
    intro q h
    obtain ⟨t,ht,rfl⟩ := mem_image.mp h
    obtain ⟨x,y,z⟩ := (show t.1∈S ∧ t.2.1∈S ∧ t.2.2∈S by simpa [cube] using ht)
    have a := mem_Icc.mp (inside x)
    have b := mem_Icc.mp (inside y)
    have c := mem_Icc.mp (inside z)
    exact mem_Icc.mpr (by dsimp [score]; constructor <;> omega)
  apply (card_le_card sub).trans
  rw [Nat.card_Icc]; omega

theorem extremizer (N : ℕ) : ∃ S : Finset ℕ,S⊆Icc 1 N ∧ ZhaoSolutionFree S ∧ S.card=g N := by
  let T := {k : ℕ | ∃ S : Finset ℕ,S⊆Icc 1 N ∧ ZhaoSolutionFree S ∧ S.card=k}
  have ne : T.Nonempty := ⟨0,∅,empty_subset _,by simp [ZhaoSolutionFree],rfl⟩
  have bounded : BddAbove T := by
    refine ⟨N,?_⟩
    rintro k ⟨S,sub,_,rfl⟩
    simpa using card_le_card sub
  exact Nat.sSup_mem ne bounded

theorem canonical (N : ℕ) : 2*(g N)^3 ≤ 2*(6*N-5)+g N*(g N-1) := by
  obtain ⟨S,inside,free,card⟩ := extremizer N
  have h := exact_count S free
  have v := image_bound inside
  rw [←card]
  omega

end Green16ZhaoMaximumCount

#print axioms Green16ZhaoMaximumCount.canonical
