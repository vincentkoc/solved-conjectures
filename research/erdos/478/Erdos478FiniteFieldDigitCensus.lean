import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

/-! Counting nonsquares and permuting prime-field values by an exponent
coprime to the multiplicative group order. -/

namespace Erdos478.PrimeLengthSieve
open Finset Function
open scoped Classical
noncomputable section

def nonsquareValues (F : Type*) [Field F] [Fintype F] : Finset F :=
  univ.filter (fun x : F => ¬IsSquare x)

theorem field_nonsquare_count (F : Type*) [Field F] [Fintype F] (odd : ringChar F≠2) :
    2*(nonsquareValues F).card+1=Fintype.card F := by
  unfold nonsquareValues
  classical
  have atPoint (x : F) :
      2*(if ¬IsSquare x then (1:ℤ) else 0)+(if x=0 then 1 else 0)=1-quadraticChar F x := by
    by_cases zero : x=0
    · simp [zero]
    by_cases sq : IsSquare x
    · simp [zero,sq,(quadraticChar_one_iff_isSquare zero).mpr sq]
    · simp [zero,sq,quadraticChar_neg_one_iff_not_isSquare.mpr sq]
  have identity := sum_congr (s₁:=univ) rfl (fun x _ => atPoint x)
  simp only [sum_add_distrib,←mul_sum,sum_sub_distrib,quadraticChar_sum_zero odd,
    sub_zero,sum_boole,sum_const,card_univ,nsmul_eq_mul,mul_one] at identity
  have zeroSet : univ.filter (fun x : F => x=0)={0} := by ext x; simp
  rw [zeroSet,card_singleton,Int.natCast_one] at identity
  exact_mod_cast identity

theorem prime_field_power_bijective {q k : ℕ} [Fact q.Prime] (pos : 0<k) (cop : (q-1).Coprime k) :
    Bijective (fun a : ZMod q => a^k) := by
  apply Finite.injective_iff_bijective.mp
  intro a b eq
  by_cases ha : a=0
  · subst a
    simpa [pos.ne',eq_comm] using eq
  by_cases hb : b=0
  · subst b
    simpa [pos.ne'] using eq
  have unitCop : (Nat.card (ZMod q)ˣ).Coprime k := by
    simpa only [Nat.card_eq_fintype_card,ZMod.card_units] using cop
  have u : Units.mk0 a ha=Units.mk0 b hb :=
    (powCoprime unitCop).injective (Units.ext eq)
  exact congrArg Units.val u

#print axioms nonsquareValues
#print axioms field_nonsquare_count
#print axioms prime_field_power_bijective
end
end Erdos478.PrimeLengthSieve
