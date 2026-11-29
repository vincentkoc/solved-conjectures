import Erdos722DiagonalWordPeriods
import Erdos722PeriodKernelDescent

/-! # The index cost of any Latin edit preserving diagonal translations -/
namespace Erdos722.DiagonalPeriods

open FourPoint LatinFillings PathTransport EditSpectrum IndexTwoMotions Finset
open FourSymbolTranslations (symbolDirection)
noncomputable section

def splitWord : Word ≃ S × (S × S) where
  toFun v := (symbolDirection (v 0),differences (symbolDirection (v 0)) (symbolDirection (v 1)) (symbolDirection (v 2)))
  invFun p := ![symbolDirection.symm p.1,symbolDirection.symm (p.1 ^^^ p.2.1),
    symbolDirection.symm (p.1 ^^^ p.2.2)]
  left_inv v := by
    have cancel : ∀ a b : S, a ^^^ (a ^^^ b)=b := by decide +kernel
    funext i
    fin_cases i <;> simp [differences,cancel]
  right_inv p := by
    have cancel : ∀ a b : S, a ^^^ (a ^^^ b)=b := by decide +kernel
    obtain ⟨a,b,c⟩ := p
    simp [differences,cancel]

def periodEquiv (q : Quasigroup) (h : Diagonal q.val) :
    IndexTwoMotions.periods q ≃ S × ↥(periods (q.val 0)) where
  toFun v := ((splitWord v.val).1,⟨(splitWord v.val).2,(word_period_iff q h v.val).1 v.prop⟩)
  invFun p := ⟨splitWord.symm (p.1,p.2.val),(word_period_iff q h _).2 (by
    change (splitWord (splitWord.symm (p.1,p.2.val))).2 ∈ _
    simpa only [Equiv.apply_symm_apply] using p.2.prop)⟩
  left_inv v := Subtype.ext (splitWord.symm_apply_apply _)
  right_inv p := by
    apply Prod.ext
    · change (splitWord (splitWord.symm (p.1,p.2.val))).1=p.1
      rw [Equiv.apply_symm_apply]
    · apply Subtype.ext
      change (splitWord (splitWord.symm (p.1,p.2.val))).2=p.2.val
      rw [Equiv.apply_symm_apply]

attribute [local instance 2000] Finset.decidableDforallFinset

theorem allowed_sizes : ∀ V ∈ allowedPeriods, V.card=4 ∨ V.card=8 ∨ V.card=16 := by
  decide +kernel

theorem local_cost (q : Quasigroup) (h : Diagonal q.val) :
    (IndexTwoMotions.periods q).index * (periods (q.val 0)).card = 16 := by
  have m := (IndexTwoMotions.periods q).index_mul_card
  rw [Nat.card_congr (periodEquiv q h),Nat.card_prod,Nat.card_eq_fintype_card (α:=S),
    Nat.card_eq_fintype_card (α:=↥(periods (q.val 0))),Fintype.card_fin,Fintype.card_coe] at m
  have total : Nat.card Word=64 := by simp [Word,Fibre]
  rw [total] at m
  rw [←Nat.mul_left_comm] at m
  omega

theorem local_index_le_four (q : Quasigroup) (diag : ∀ w : Fibre, Period q (fun _ => w)) :
    (IndexTwoMotions.periods q).index ≤ 4 := by
  have h := (diagonal_iff q).2 diag
  have cert := local_cost q h
  obtain sz|sz|sz := allowed_sizes _ (square_periods (good_of_latin q h)) <;> rw [sz] at cert <;> omega

#print axioms periodEquiv
#print axioms local_cost
#print axioms local_index_le_four
end
end Erdos722.DiagonalPeriods
