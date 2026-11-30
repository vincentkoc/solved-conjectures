import Erdos478PrimeSquareDigits
import Erdos478PrimeUnitLifts

/-! Chinese remainder coordinates for reduced integer classes. Choosing
a positive representative of the old unit fixes all older moduli. -/

namespace Erdos478.PrimeLengthSieve
open Finset
noncomputable section

def unitCRT {m n : ℕ} (h : m.Coprime n) : (ZMod (m*n))ˣ ≃* (ZMod m)ˣ × (ZMod n)ˣ :=
  (Units.mapEquiv (ZMod.chineseRemainder h).toMulEquiv).trans MulEquiv.prodUnits

theorem crt_unit_nat {m n k : ℕ} (h : m.Coprime n) (hmn : k.Coprime (m*n))
    (hm : k.Coprime m) (hn : k.Coprime n) :
    unitCRT h (ZMod.unitOfCoprime k hmn)=(ZMod.unitOfCoprime k hm,ZMod.unitOfCoprime k hn) := by
  have comp : ZMod.chineseRemainder h ((ZMod.unitOfCoprime k hmn : (ZMod (m*n))ˣ) : ZMod (m*n)) =
      ((k:ZMod m),(k:ZMod n)) := by
    rw [ZMod.coe_unitOfCoprime,map_natCast]; rfl
  apply Prod.ext
  · apply Units.ext
    change ((ZMod.chineseRemainder h) ((ZMod.unitOfCoprime k hmn : (ZMod (m*n))ˣ) : ZMod (m*n))).1 = _
    rw [ZMod.coe_unitOfCoprime k hm]
    exact congrArg Prod.fst comp
  · apply Units.ext
    change ((ZMod.chineseRemainder h) ((ZMod.unitOfCoprime k hmn : (ZMod (m*n))ˣ) : ZMod (m*n))).2 = _
    rw [ZMod.coe_unitOfCoprime k hn]
    exact congrArg Prod.snd comp

theorem lift_unit_nat {m n k : ℕ} (h : m∣n) (hn : k.Coprime n) (hm : k.Coprime m) :
    ZMod.unitsMap h (ZMod.unitOfCoprime k hn)=ZMod.unitOfCoprime k hm := by
  apply Units.ext
  change ZMod.castHom h (ZMod m) ((ZMod.unitOfCoprime k hn : (ZMod n)ˣ) : ZMod n)=_
  rw [ZMod.coe_unitOfCoprime,map_natCast,ZMod.coe_unitOfCoprime]

def classExponent {m : ℕ} (u : (ZMod m)ˣ) := (u:ZMod m).val+m

theorem class_exponent_pos {m : ℕ} [NeZero m] (u : (ZMod m)ˣ) : 0<classExponent u :=
  Nat.add_pos_right _ (NeZero.pos m)

theorem class_exponent_coprime {m : ℕ} (u : (ZMod m)ˣ) : (classExponent u).Coprime m := by
  simpa only [classExponent,Nat.coprime_add_self_left] using ZMod.val_coe_unit_coprime u

theorem class_exponent_mod {m k : ℕ} [NeZero m] (hk : k.Coprime m) :
    k≡classExponent (ZMod.unitOfCoprime k hk) [MOD m] := by
  change k%m=_ % m
  rw [classExponent,ZMod.coe_unitOfCoprime,ZMod.val_natCast,Nat.add_mod_right,Nat.mod_mod]

#print axioms unitCRT
#print axioms crt_unit_nat
#print axioms lift_unit_nat
#print axioms classExponent
#print axioms class_exponent_pos
#print axioms class_exponent_coprime
#print axioms class_exponent_mod
end
end Erdos478.PrimeLengthSieve
