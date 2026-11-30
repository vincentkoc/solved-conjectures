import Erdos478PrimeLengthResidueWeight
import Erdos478BinaryGapSieveFields

/-! The CRT enumeration represents exactly the reduced residue classes
admitted by the local Galois tests. -/

namespace Erdos478.PrimeLengthSieve
open Finset
noncomputable section

def decodeResidue (n : ℕ) : ℕ × ℕ × ℕ := (n % 180, n % 7, n % 31)

theorem encode_decode (n : ℕ) : encodeResidue (decodeResidue n) = n % 39060 := by
  let e := encodeResidue (decodeResidue n)
  have h := residue_coordinates (decodeResidue n)
  have a : e ≡ n [MOD 180] := by simpa [e, decodeResidue, Nat.ModEq] using h.1
  have b : e ≡ n [MOD 7] := by simpa [e, decodeResidue, Nat.ModEq] using h.2.1
  have c : e ≡ n [MOD 31] := by simpa [e, decodeResidue, Nat.ModEq] using h.2.2
  have m := (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 180 (7 * 31))).mp
    ⟨a, (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 7 31)).mp ⟨b, c⟩⟩
  change e % 39060 = n % 39060 at m
  simpa [e, encodeResidue] using m

theorem decode_encode {x : ℕ × ℕ × ℕ} (hx : x ∈ unitTriples) :
    decodeResidue (encodeResidue x) = x := by
  have bounds := unit_coordinate_bounds hx
  have h := residue_coordinates x
  exact Prod.ext (by change encodeResidue x % 180 = x.1; omega) (Prod.ext
    (by change encodeResidue x % 7 = x.2.1; omega) (by change encodeResidue x % 31 = x.2.2; omega))

private theorem decode_mod (n : ℕ) : decodeResidue (n % 39060) = decodeResidue n := by
  simp only [decodeResidue, Nat.mod_mod_of_dvd _ (by decide : 180 ∣ 39060),
    Nat.mod_mod_of_dvd _ (by decide : 7 ∣ 39060), Nat.mod_mod_of_dvd _ (by decide : 31 ∣ 39060)]

private theorem cop_remainder (n q : ℕ) : (n % q).Coprime q ↔ n.Coprime q := by
  change Nat.gcd (n % q) q = 1 ↔ Nat.gcd n q = 1
  rw [← Nat.gcd_rec q n, Nat.gcd_comm q n]

theorem residue_membership_iff (n : ℕ) :
    n % 39060 ∈ primeLengthResidues ↔ n.Coprime 39060 ∧ localClasses n := by
  have unit : decodeResidue n ∈ unitTriples ↔ n.Coprime 39060 := by
    simp only [decodeResidue, unitTriples, mem_product, unitReps, mem_filter, mem_range,
      Nat.mod_lt _ (by decide : 0 < 180), Nat.mod_lt _ (by decide : 0 < 7),
      Nat.mod_lt _ (by decide : 0 < 31), true_and, cop_remainder]
    rw [show 39060 = 180 * (7 * 31) by decide, Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right]
  have decoded : n % 39060 ∈ primeLengthResidues ↔ decodeResidue n ∈ goodTriples := by
    constructor
    · intro h
      obtain ⟨x, hx, e⟩ := mem_image.mp h
      have id := decode_encode (mem_sdiff.mp hx).1
      rw [e, decode_mod] at id
      exact id ▸ hx
    · intro h
      exact mem_image.mpr ⟨decodeResidue n, h, encode_decode n⟩
  rw [decoded, goodTriples, mem_sdiff, unit]
  apply and_congr_right
  intro cop
  have coords := unit.mpr cop
  obtain ⟨a, b, c⟩ : n % 180 ∈ unitReps 180 ∧ n % 7 ∈ unitReps 7 ∧ n % 31 ∈ unitReps 31 := by
    simpa [unitTriples, decodeResidue] using coords
  simp only [missedTriples, decodeResidue, mem_product, miss180, miss7, miss31,
    mem_filter, a, b, c, true_and, Nat.mod_mod_of_dvd _ (by decide : 36 ∣ 180),
    Nat.mod_mod_of_dvd _ (by decide : 15 ∣ 180), localClasses, ternaryClass, BinaryGap.broad, binaryExtra]
  simp only [not_and_or, not_not, or_comm, or_left_comm, or_assoc]

theorem residue_bounds {r : ℕ} (h : r ∈ primeLengthResidues) : r < 39060 ∧ r.Coprime 39060 := by
  obtain ⟨x, _, rfl⟩ := mem_image.mp h
  have bound : encodeResidue x < 39060 := Nat.mod_lt _ (by decide)
  exact ⟨bound, ((residue_membership_iff _).mp (by simpa [Nat.mod_eq_of_lt bound] using h)).1⟩

theorem sieve_totient : Nat.totient 39060 = 8640 := by
  rw [show 39060 = 180 * 217 by decide, Nat.totient_mul (by decide : Nat.Coprime 180 217)]
  decide +kernel

#print axioms decodeResidue
#print axioms encode_decode
#print axioms decode_encode
#print axioms residue_membership_iff
#print axioms residue_bounds
#print axioms sieve_totient
end
end Erdos478.PrimeLengthSieve
