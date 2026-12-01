import Mathlib.Algebra.Field.MinimalAxioms
import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic

/-! A finite model of the binary cubic field in the basis 1, X, X² modulo X³+X+1. -/

namespace Erdos722.OctetCharts

structure Octet where
  bits : Fin 8
deriving DecidableEq

def bitsEquiv : Fin 8 ≃ Octet := ⟨Octet.mk,Octet.bits,fun _ ↦ rfl,fun _ ↦ rfl⟩

instance octetFintype : Fintype Octet := Fintype.ofEquiv _ bitsEquiv

def digit (n : ℕ) : Octet := ⟨⟨n%8,Nat.mod_lt _ (by decide)⟩⟩

def productTable : Fin 8 → Fin 8 → ℕ := ![![0,0,0,0,0,0,0,0],
  ![0,1,2,3,4,5,6,7],
  ![0,2,4,6,3,1,7,5],
  ![0,3,6,5,7,4,1,2],
  ![0,4,3,7,6,2,5,1],
  ![0,5,1,4,2,7,3,6],
  ![0,6,7,1,5,3,2,4],
  ![0,7,5,2,1,6,4,3]]

def inverseTable : Fin 8 → ℕ := ![0,1,5,6,7,2,3,4]

instance octetZero : Zero Octet := ⟨digit 0⟩
instance octetOne : One Octet := ⟨digit 1⟩
instance octetAdd : Add Octet := ⟨fun x y ↦ digit (x.bits.val ^^^ y.bits.val)⟩
instance octetMul : Mul Octet := ⟨fun x y ↦ digit (productTable x.bits y.bits)⟩
instance octetNeg : Neg Octet := ⟨id⟩
instance octetInv : Inv Octet := ⟨fun x ↦ digit (inverseTable x.bits)⟩

instance octetField : Field Octet := Field.ofMinimalAxioms Octet
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel)
  (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

instance octetChar : CharP Octet 2 := (CharP.charP_iff_prime_eq_zero (R:=Octet) Nat.prime_two).mpr (by decide)

theorem octet_card : Fintype.card Octet=8 := (Fintype.card_congr bitsEquiv.symm).trans (Fintype.card_fin _)

#print axioms octetField
#print axioms octetChar
#print axioms octet_card
end Erdos722.OctetCharts
