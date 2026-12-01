import Green51LowWeightTraceWords

/-! # Exact binomial mass of the generator Hamming ball -/

open scoped Pointwise

open Finset Green51FibreBalance Green51SparseOrbitCounts Green51BalancedOmissions
open scoped Classical BigOperators

namespace Green51ShearErasureCodes

noncomputable def wordSet (t : ℕ) : (Fin t → F) ≃ Finset (Fin t) where
  toFun y := univ.filter (fun j => y j≠0)
  invFun S := fun j => if j∈S then 1 else 0
  left_inv y := by
    funext j
    have bit : ∀ b : F,b=0 ∨ b=1 := by decide
    rcases bit (y j) with h|h <;> simp [h]
  right_inv S := by
    ext j
    by_cases h : j∈S <;> simp [h]

theorem ball_subsets (t d : ℕ) :
    (univ.filter fun S : Finset (Fin t) => S.card≤d).card=∑ k∈range (d+1),t.choose k := by
  classical
  let A := fun k => (univ : Finset (Fin t)).powersetCard k
  have dis : (↑(range (d+1)) : Set ℕ).PairwiseDisjoint A := by
    intro i _ j _ ne
    apply disjoint_left.mpr
    intro S hi hj
    exact ne ((mem_powersetCard.mp hi).2.symm.trans (mem_powersetCard.mp hj).2)
  have eq : (univ.filter fun S : Finset (Fin t) => S.card≤d)=(range (d+1)).biUnion A := by
    ext S
    constructor
    · intro h
      exact mem_biUnion.mpr ⟨S.card,mem_range.mpr (by have := (mem_filter.mp h).2; omega),
        mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
    · intro h
      obtain ⟨k,hk,mem⟩ := mem_biUnion.mp h
      exact mem_filter.mpr ⟨mem_univ _,(mem_powersetCard.mp mem).2.le.trans (by have := mem_range.mp hk;omega)⟩
  rw [eq,card_biUnion dis]
  simp only [A,card_powersetCard,card_univ,Fintype.card_fin]

theorem binomial_mass (t d : ℕ) :
    mass t d=((∑ k∈range (d+1),t.choose k:ℕ):ℝ)/2^t := by
  classical
  have count : (univ.filter fun y : Fin t → F => ball y d).card =
      (univ.filter fun S : Finset (Fin t) => S.card≤d).card := by
    apply card_equiv (wordSet t)
    intro y
    simp [ball,wordSet]
  rw [mass,event_card,count_filter,count,ball_subsets]
  simp [Fintype.card_fun,ZMod.card]

end Green51ShearErasureCodes

#print axioms Green51ShearErasureCodes.wordSet
#print axioms Green51ShearErasureCodes.ball_subsets
#print axioms Green51ShearErasureCodes.binomial_mass
