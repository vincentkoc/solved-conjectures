import Green33CoreSquareCenters
import Mathlib.NumberTheory.Niven

/-! The Fourier slope is an algebraic integer. Away from the zero
fiber the Fourier correction is one half plus an algebraic integer. -/
namespace Green33SquareRootSieve
open Finset Green33CoreSpectrum
open scoped Classical
variable {K:Type*} [AddCommGroup K] [Fintype K] [DecidableEq K]

private theorem char_integral (χ:AddChar K ℂ) (a:K):IsIntegral ℤ (χ a) := by
  refine .of_pow (Fintype.card_pos (α:=K)) ?_
  rw [←χ.map_nsmul_eq_pow,card_nsmul_eq_zero,χ.map_zero_eq_one]
  exact isIntegral_one

private theorem nonzero_sum (a:K) (nz:a≠0) : (∑ j:Freq K,j.val (-a))= -1 := by
  let val (χ:AddChar K ℂ):=χ (-a)
  have part:=sum_erase_add univ val (mem_univ (0:AddChar K ℂ))
  rw [sum_subtype (p:=fun χ:AddChar K ℂ=>χ≠0) (univ.erase 0) (by simp) val] at part
  have all:(∑ χ:AddChar K ℂ,val χ)=0:=by simp [val,AddChar.sum_apply_eq_ite,nz]
  rw [all] at part
  change (∑ j:Freq K,j.val (-a))+1=0 at part
  linear_combination part

/-- The leading amplitude and the shifted correction at every nonzero fiber
are algebraic integers, independently of the finite sign pattern. -/
theorem mask_integrals (S:Finset (Freq K)) (half:∀ z:K,∃ u,u+u=z) (a:K) (nz:a≠0) :
    IsIntegral ℤ (mask (pattern S) a) ∧ IsIntegral ℤ (mask (offset half S) a-1/2) := by
  let R:=integralClosure ℤ ℂ
  have hχ (j:Freq K):j.val (-a)∈R:=char_integral j.val (-a)
  have bit (j:Freq K):pattern S j=1 ∨ pattern S j= -1 := by simp only [pattern];split <;> simp
  constructor
  · change (∑ j:Freq K,j.val (-a)*(pattern S j:ℂ))∈R
    apply R.sum_mem;intro j _
    rcases bit j with h|h
    · simpa [h] using hχ j
    · simpa [h] using R.neg_mem (hχ j)
  · let b (j:Freq K):ℂ:=if pattern S j=pattern S (twice half j) then 0 else j.val (-a)
    have each (j:Freq K):j.val (-a)*(offset half S j:ℂ)= -(j.val (-a))/2+b j := by
      rcases bit j with h|h <;> rcases bit (twice half j) with d|d <;> norm_num [offset,b,h,d] <;> ring
    have eq:mask (offset half S) a-1/2=∑ j,b j := by
      simp only [mask,each,sum_add_distrib,←sum_div,sum_neg_distrib,nonzero_sum a nz]
      ring
    rw [eq]
    change (∑ j,b j)∈R
    apply R.sum_mem;intro j _
    dsimp only [b];split
    · exact R.zero_mem
    · exact hχ j

#print axioms mask_integrals
end Green33SquareRootSieve
