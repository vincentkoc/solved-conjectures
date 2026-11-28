import Erdos722LatinTranslationIncidences

/-! # Packing four directions and their support into base-four and binary words -/
namespace Erdos722.FourSymbolTranslations
open Finset LatinFillings
abbrev Packed := Fin 256
abbrev Pattern := Fin 16

def decodeDirection (v : Packed) (j : S) : S := Fin.ofNat 4 (v.val / 4^j.val)

def encodeDirection (u : Word) : Packed := Fin.ofNat 256
  ((u 0).val+4*(u 1).val+16*(u 2).val+64*(u 3).val)

private theorem decode_encode : ∀ u : Word, ∀ j, decodeDirection (encodeDirection u) j=u j := by
  decide +kernel

private theorem encode_decode : ∀ v : Packed, encodeDirection (decodeDirection v)=v := by
  decide +kernel

def pack : Word ≃ Packed where
  toFun := encodeDirection
  invFun := decodeDirection
  left_inv u := funext (decode_encode u)
  right_inv := encode_decode

def pattern (v : Packed) : Pattern := Fin.ofNat 16
  (((decodeDirection v 0 != 0).toNat)+2*((decodeDirection v 1 != 0).toNat)+
    4*((decodeDirection v 2 != 0).toNat)+8*((decodeDirection v 3 != 0).toNat))

def weight (v : Pattern) : ℕ := (List.range 4).countP (fun j => v.val.testBit j)

private theorem same_bits : ∀ x y : Pattern, (∀ j : S, x.val.testBit j.val=y.val.testBit j.val) → x=y := by
  decide +kernel

private theorem bits : ∀ v : Packed, ∀ j : S, (pattern v).val.testBit j.val=(decodeDirection v j != 0) := by
  decide +kernel

theorem pattern_eq_iff (x y : Packed) : pattern x=pattern y ↔ mask (decodeDirection x)=mask (decodeDirection y) := by
  constructor
  · intro eq
    funext j
    change (decodeDirection x j != 0)=(decodeDirection y j != 0)
    rw [←bits,←bits,eq]
  · intro eq
    apply same_bits
    intro j
    rw [bits,bits]
    exact congrFun eq j

def patternSet (m : Pattern) := (univ : Finset Packed).filter fun v => pattern v=m

private theorem pattern_sizes : ∀ m : Pattern, (patternSet m).card=3^weight m := by
  set_option maxRecDepth 100000 in
  set_option maxHeartbeats 2000000 in
  decide +kernel

theorem direction_count (v : Word) : Nat.card (DirectionsOf (mask v))=3^weight (pattern (pack v)) := by
  have eq : DirectionsOf (mask v) ≃ (patternSet (pattern (pack v))) :=
    pack.subtypeEquiv fun u => by
      simp only [patternSet,mem_filter,mem_univ,true_and,pattern_eq_iff]
      change _ ↔ mask (pack.symm (pack u))=mask (pack.symm (pack v))
      rw [Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rw [Nat.card_congr eq,Nat.card_eq_fintype_card,Fintype.card_coe,pattern_sizes]

#print axioms Packed
#print axioms Pattern
#print axioms decodeDirection
#print axioms encodeDirection
#print axioms pack
#print axioms pattern
#print axioms weight
#print axioms pattern_eq_iff
#print axioms patternSet
#print axioms direction_count
end Erdos722.FourSymbolTranslations
