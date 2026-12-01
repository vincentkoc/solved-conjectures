import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Tactic

/-! Moving one element from a larger residue class to a smaller one
increases every coefficient of the collision-free subset polynomial. -/
namespace Erdos478.BirthdayBounds
open Polynomial Multiset
open scoped Polynomial

noncomputable def factor (n : ℕ) : ℕ[X] := 1+(n : ℕ[X])*X
noncomputable def enumerator (S : Multiset ℕ) : ℕ[X] := (S.map factor).prod
def energy (S : Multiset ℕ) : ℕ := (S.map fun n ↦ n^2).sum

theorem smooth_pair (b g : ℕ) (R : Multiset ℕ) :
    enumerator ((b+g+1)::ₘ(b+1)::ₘR)=enumerator ((b+g+2)::ₘb::ₘR)+
      (g+1 : ℕ[X])*X^2*enumerator R := by
  simp only [enumerator,map_cons,prod_cons,factor,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  ring

theorem balance_histogram (S : Multiset ℕ) : ∃ T : Multiset ℕ,T.card=S.card ∧ T.sum=S.sum ∧
    (∀ a∈T,∀ b∈T,a≤b+1) ∧ ∀ h : ℕ,(enumerator S).coeff h≤(enumerator T).coeff h := by
  generalize en : energy S=z
  induction z using Nat.strong_induction_on generalizing S with
  | h z ih =>
    by_cases close : ∀ a∈S,∀ b∈S,a≤b+1
    · exact ⟨S,rfl,rfl,close,fun _ ↦ le_rfl⟩
    · push Not at close
      obtain ⟨a,ha,b,hb,far⟩ := close
      obtain ⟨R,rfl⟩ := exists_cons_of_mem ha
      obtain ⟨R,rfl⟩ := exists_cons_of_mem ((mem_cons.mp hb).resolve_left (by omega))
      let g := a-b-2
      have ea : a=b+g+2 := by dsimp [g];omega
      let T := (b+g+1)::ₘ(b+1)::ₘR
      have lower : energy T<z := by
        rw [←en,ea]
        simp only [T,energy,map_cons,sum_cons]
        nlinarith
      obtain ⟨U,cu,su,spread,mon⟩ := ih _ lower T rfl
      refine ⟨U,?_,?_,spread,fun h ↦ le_trans ?_ (mon h)⟩
      · simpa only [T,card_cons] using cu
      · exact su.trans (show T.sum=(a::ₘb::ₘR).sum by
          simp only [T,sum_cons];omega)
      · change (enumerator (a::ₘb::ₘR)).coeff h≤(enumerator ((b+g+1)::ₘ(b+1)::ₘR)).coeff h
        rw [ea,smooth_pair,coeff_add]
        omega

#print axioms factor
#print axioms enumerator
#print axioms energy
#print axioms smooth_pair
#print axioms balance_histogram
end Erdos478.BirthdayBounds
