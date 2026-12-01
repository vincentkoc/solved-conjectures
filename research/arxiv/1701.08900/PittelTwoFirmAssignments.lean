import PittelRankHistogram

/-! Classification of the four possible rank assignments when there are two firms. -/

set_option pp.fullNames true
open Finset
open scoped Classical

namespace Arxiv.«1701.08900».RankPatterns

def Cross {W : Type*} (r : Rows 2 W) (w : W → Equiv.Perm (Fin 2)) : Prop :=
  r 0 0=r 1 1 ∧ r 1 0=r 0 1 ∧ w (r 0 0) 1 ≤ w (r 0 0) 0 ∧ w (r 1 0) 0 ≤ w (r 1 0) 1

theorem valid_two {W : Type*} (r : Rows 2 W) (w : W → Equiv.Perm (Fin 2)) :
    (Valid r w ![0,0] ↔ r 0 0 ≠ r 1 0) ∧
    (Valid r w ![1,0] ↔ r 0 0=r 1 0 ∧ w (r 0 0) 1 ≤ w (r 0 0) 0) ∧
    (Valid r w ![0,1] ↔ r 0 0=r 1 0 ∧ w (r 1 0) 0 ≤ w (r 1 0) 1) ∧
    (Valid r w ![1,1] ↔ Cross r w) := by
  have h₀ : r 0 0 ≠ r 0 1 := (r 0).injective.ne (by decide)
  have h₁ : r 1 0 ≠ r 1 1 := (r 1).injective.ne (by decide)
  simp [Valid,Cross,Function.Injective,Fin.forall_fin_two,Fin.exists_fin_two]
  grind

theorem two_count {W : Type*} (r : Rows 2 W) (w : W → Equiv.Perm (Fin 2)) :
    slotCount r w = if Cross r w then 2 else 1 := by
  classical
  let test := fun s : Fin 2 → Fin 2 => if Valid r w s then 1 else 0
  have hsum : slotCount r w=∑ s, test s := by
    simp [slotCount,test,Nat.card_eq_fintype_card,Fintype.card_subtype]
  rw [hsum,← (finTwoArrowEquiv (Fin 2)).symm.sum_comp test,Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  change ((if Valid r w ![0,0] then 1 else 0)+(if Valid r w ![0,1] then 1 else 0))+
      ((if Valid r w ![1,0] then 1 else 0)+(if Valid r w ![1,1] then 1 else 0))=_
  obtain ⟨h₀,h₁,h₂,h₃⟩ := valid_two r w
  simp only [h₀,h₁,h₂,h₃]
  by_cases h : r 0 0=r 1 0
  · have hnc : ¬ Cross r w := by
      intro hc
      exact ((r 1).injective.ne (by decide : (0:Fin 2) ≠ 1)) (h.symm.trans hc.1)
    have hw : w (r 1 0) 0 ≠ w (r 1 0) 1 := (w _).injective.ne (by decide)
    simp [h,hnc]
    split_ifs <;> omega
  · simp [h]
    split_ifs <;> decide

#print axioms Arxiv.«1701.08900».RankPatterns.valid_two
#print axioms Arxiv.«1701.08900».RankPatterns.two_count

end Arxiv.«1701.08900».RankPatterns
