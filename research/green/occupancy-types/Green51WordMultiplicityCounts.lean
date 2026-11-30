import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-! # Counting words with prescribed letter multiplicities -/

open scoped Pointwise

open Finset MvPolynomial Function
namespace Green51OccupancyTypes
open scoped Classical
variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]

def multiplicity (w : X → Y) (y : Y) := (univ.filter fun i => w i=y).card

noncomputable def words (X : Type*) [Fintype X] (m : Y → ℕ) := univ.filter fun w : X → Y => multiplicity w=m

noncomputable def index (m : Y → ℕ) : Y →₀ ℕ := Finsupp.indicator univ (fun y _ => m y)

@[simp] theorem index_apply (m : Y → ℕ) (y : Y) : index m y=m y := Finsupp.indicator_of_mem (mem_univ _) _

theorem index_injective : Injective (index (Y:=Y)) := by
  intro f g eq;funext y;simpa using DFunLike.congr_fun eq y

theorem monomial_word (w : X → Y) :
    (∏ i:X,(MvPolynomial.X (w i) : MvPolynomial Y ℕ))=∏ y:Y,MvPolynomial.X y^(multiplicity w y) := by
  simpa only [prod_const,multiplicity] using (prod_fiberwise' (univ : Finset X) w (fun y => (MvPolynomial.X y : MvPolynomial Y ℕ))).symm

theorem word_coefficient (m : Y → ℕ) :
    coeff (index m) ((∑ y:Y,(MvPolynomial.X y : MvPolynomial Y ℕ))^(Fintype.card X))=(words X m).card := by
  classical
  have power : (∑ y:Y,(MvPolynomial.X y : MvPolynomial Y ℕ))^(Fintype.card X)=
      ∑ w:X → Y,∏ i:X,MvPolynomial.X (w i) := by
    simpa only [prod_const,card_univ] using Fintype.prod_sum (fun (_ : X) (y : Y) => (MvPolynomial.X y : MvPolynomial Y ℕ))
  rw [power,coeff_sum]
  calc
    _ = ∑ w:X → Y,if multiplicity w=m then 1 else 0 := by
      apply sum_congr rfl;intro w hw
      rw [monomial_word,coeff_prod_X_pow]
      change (if index m=index (multiplicity w) then 1 else 0)=_
      by_cases h : m=multiplicity w <;> simp [index_injective.eq_iff,h,eq_comm]
    _ = _ := by
      rw [sum_boole]
      simp only [Nat.cast_id]
      apply congrArg Finset.card
      ext w
      simp [words]

theorem word_multinomial (m : Y → ℕ) (total : (∑ y:Y,m y)=Fintype.card X) :
    (words X m).card=Nat.multinomial univ m := by
  have full : (index m).sum (fun _ j => j)=Fintype.card X := by
    rw [Finsupp.sum_of_support_subset _ (subset_univ _) _ (by simp)]
    simpa only [index_apply] using total
  rw [←word_coefficient,coeff_sum_X_pow_of_fintype,if_pos full,
    Finsupp.multinomial_eq_of_support_subset (subset_univ _)]
  rw [show (⇑(index m) : Y → ℕ)=m from funext (index_apply m)]
  exact Nat.cast_id _

theorem factorial_count (m : Y → ℕ) (total : (∑ y:Y,m y)=Fintype.card X) :
    (words X m).card*(∏ y:Y,(m y).factorial)=(Fintype.card X).factorial := by
  rw [word_multinomial m total,mul_comm,←total]
  exact Nat.multinomial_spec _ _

end Green51OccupancyTypes

#print axioms Green51OccupancyTypes.multiplicity
#print axioms Green51OccupancyTypes.words
#print axioms Green51OccupancyTypes.index
#print axioms Green51OccupancyTypes.index_apply
#print axioms Green51OccupancyTypes.index_injective
#print axioms Green51OccupancyTypes.monomial_word
#print axioms Green51OccupancyTypes.word_coefficient
#print axioms Green51OccupancyTypes.word_multinomial
#print axioms Green51OccupancyTypes.factorial_count
