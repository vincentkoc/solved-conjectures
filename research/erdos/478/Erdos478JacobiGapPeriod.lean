import Erdos478FallingDiscriminantWitnesses
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-! A common, possibly nonminimal arithmetic period for the fourteen signs.
The individual integral discriminants need no factorization. -/
namespace Erdos478.JacobiClasses
open DiscriminantCharacters Finset
noncomputable section

def discrAt (i : Fin 14) := gapDiscriminant (lengthAt i)

theorem discr_ne (i : Fin 14) : discrAt i≠0 := by
  intro h
  have no := discriminants_independent (S:={i}) (singleton_nonempty i)
  change gapDiscriminant (lengthAt i)=0 at h
  exact no (by simp [h])

def commonPeriod := ∏ i : Fin 14,4*(discrAt i).natAbs

theorem localPeriod_dvd (i : Fin 14) : 4*(discrAt i).natAbs ∣ commonPeriod := by
  unfold commonPeriod
  exact dvd_prod_of_mem (fun j : Fin 14 ↦ 4*(discrAt j).natAbs) (mem_univ i)

theorem period_pos : 0<commonPeriod := by
  unfold commonPeriod
  exact Finset.prod_pos fun i _ ↦ Nat.mul_pos (by decide) (Int.natAbs_pos.mpr (discr_ne i))

theorem period_even : 4 ∣ commonPeriod :=
  (dvd_mul_right 4 (discrAt 0).natAbs).trans (localPeriod_dvd 0)

theorem symbol_period {a b : ℕ} (ha : Odd a) (hb : Odd b) (eq : a ≡ b [MOD commonPeriod]) (i : Fin 14) :
    jacobiSym (discrAt i) a=jacobiSym (discrAt i) b := by
  have eq' := eq.of_dvd (localPeriod_dvd i)
  calc
    _ = jacobiSym (discrAt i) (a%(4*(discrAt i).natAbs)) := jacobiSym.mod_right _ ha
    _ = jacobiSym (discrAt i) (b%(4*(discrAt i).natAbs)) := congrArg _ eq'
    _ = _ := (jacobiSym.mod_right _ hb).symm

def readSign (z : ℤ) : ℤˣ := if z=1 then 1 else -1

theorem read_unit (u : ℤˣ) : readSign (u:ℤ)=u := by
  rcases Int.units_eq_one_or u with rfl|rfl <;> decide

def symbolRow (a : ℕ) (i : Fin 14) : ℤˣ := readSign (jacobiSym (discrAt i) a)

theorem row_period {a b : ℕ} (ha : Odd a) (hb : Odd b) (eq : a ≡ b [MOD commonPeriod]) :
    symbolRow a=symbolRow b := funext fun i ↦ congrArg readSign (symbol_period ha hb eq i)

#print axioms discrAt
#print axioms discr_ne
#print axioms commonPeriod
#print axioms localPeriod_dvd
#print axioms period_pos
#print axioms period_even
#print axioms symbol_period
#print axioms readSign
#print axioms read_unit
#print axioms symbolRow
#print axioms row_period
end
end Erdos478.JacobiClasses
