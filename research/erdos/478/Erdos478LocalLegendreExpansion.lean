import Erdos478LocalLagConcentration
import Erdos478LegendreWordInversion

/-! Walsh expansion for any cyclic interval, with every requested pattern
controlled by the same local shifted-product bounds. -/
namespace Erdos478.LocalSignWindows
open Finset FactorialSignWords
open scoped BigOperators Classical
variable (p : ℕ) [Fact p.Prime]

noncomputable def countWindow (x : ZMod p) (L : ℕ) (S : Finset ℕ) (e : ℕ → ℤ) :=
  ((range L).filter (fun j : ℕ ↦ matchesWord p S e (x+j))).card

def intervalTerm (x : ZMod p) (L : ℕ) (e : ℕ → ℤ) (U : Finset ℕ) :=
  (∏ i∈U,e i)*blockSum (word p U) L x

theorem interval_expansion (x : ZMod p) (L : ℕ) (S : Finset ℕ) (e : ℕ → ℤ)
    (signs : ∀ i∈S,e i=1 ∨ e i= -1) :
    (2:ℤ)^S.card*countWindow p x L S e-L=∑ U∈S.powerset.erase ∅,intervalTerm p x L e U := by
  let w := fun (j : ℕ) ↦ ∏ i∈S,(1+e i*facSign p (((x+j)+(i:ZMod p)).val))
  have count : (∑ j∈range L,w j)=(2:ℤ)^S.card*countWindow p x L S e := by
    simp only [w,pattern_indicator p S e signs,sum_ite,sum_const_zero,add_zero,sum_const,nsmul_eq_mul,countWindow]
    ring
  have expand : (∑ j∈range L,w j)=∑ U∈S.powerset,intervalTerm p x L e U := by
    simp only [w,prod_one_add,intervalTerm,blockSum,word,mul_sum,prod_mul_distrib]
    exact sum_comm
  have cut := sum_erase_add S.powerset (intervalTerm p x L e) (show ∅∈S.powerset by simp)
  have empty : intervalTerm p x L e ∅=L := by simp [intervalTerm,blockSum,word]
  rw [empty,←expand,count] at cut
  omega

theorem interval_discrepancy (x : ZMod p) (L : ℕ) (S : Finset ℕ) (e : ℕ → ℤ)
    (signs : ∀ i∈S,e i=1 ∨ e i= -1) (M : ℕ)
    (small : ∀ U⊆S,U.Nonempty → ((2:ℤ)^S.card*M)*|blockSum (word p U) L x|≤L) :
    (M:ℤ)*|(2:ℤ)^S.card*countWindow p x L S e-L|≤L := by
  let T := S.powerset.erase ∅
  let Q := (2:ℤ)^S.card
  have pos : 0<Q := by dsimp [Q];positivity
  have term (U : Finset ℕ) (hu : U∈T) : (Q*M)*|intervalTerm p x L e U|≤L := by
    have sub := mem_powerset.mp (mem_of_mem_erase hu)
    have prod : |∏ i∈U,e i|=1 := by
      rw [abs_prod]
      exact prod_eq_one (fun i hi ↦ (signs i (sub hi)).elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h]))
    rw [intervalTerm,abs_mul,prod,one_mul]
    exact small U sub (nonempty_iff_ne_empty.mpr (ne_of_mem_erase hu))
  have total := sum_le_sum term
  simp only [←mul_sum,sum_const,nsmul_eq_mul] at total
  have mass : (T.card:ℤ)≤Q := by
    dsimp [Q]
    exact_mod_cast (card_le_card (erase_subset ∅ S.powerset)).trans_eq (card_powerset S)
  rw [interval_expansion p x L S e signs]
  apply (mul_le_mul_iff_right₀ pos).mp
  calc
    _ = (Q*M)*|∑ U∈T,intervalTerm p x L e U| := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (by positivity)
    _ ≤ _ := total
    _ ≤ _ := mul_le_mul_of_nonneg_right mass (by positivity)

end Erdos478.LocalSignWindows

#print axioms Erdos478.LocalSignWindows.countWindow
#print axioms Erdos478.LocalSignWindows.intervalTerm
#print axioms Erdos478.LocalSignWindows.interval_expansion
#print axioms Erdos478.LocalSignWindows.interval_discrepancy
