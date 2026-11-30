import Mathlib.Data.Nat.Totient
import Mathlib.Tactic

/-! Count the reduced gap-length classes by independent coordinates
modulo 180, 7 and 31. The first coordinate retains the shared modulus
three of the ternary and binary-quartic tests. -/

namespace Erdos478.PrimeLengthSieve
open Finset

def unitReps (q : ℕ) : Finset ℕ := (range q).filter fun a => a.Coprime q

def miss180 : Finset ℕ := (unitReps 180).filter fun a =>
  ¬ (a % 36 = 7 ∨ a % 36 = 13 ∨ a % 36 = 17 ∨ a % 36 = 19 ∨ a % 36 = 23 ∨ a % 36 = 29 ∨
     a % 15 = 2 ∨ a % 15 = 13)

def miss7 : Finset ℕ := (unitReps 7).filter fun a => ¬ (a = 3 ∨ a = 4)

def miss31 : Finset ℕ := (unitReps 31).filter fun a =>
  ¬ (a = 4 ∨ a = 5 ∨ a = 8 ∨ a = 23 ∨ a = 26 ∨ a = 27)

def unitTriples := unitReps 180 ×ˢ (unitReps 7 ×ˢ unitReps 31)
def missedTriples := miss180 ×ˢ (miss7 ×ˢ miss31)
def goodTriples := unitTriples \ missedTriples

private theorem missed_subset : missedTriples ⊆ unitTriples := by
  intro x hx
  obtain ⟨ha, hb, hc⟩ := (show x.1 ∈ miss180 ∧ x.2.1 ∈ miss7 ∧ x.2.2 ∈ miss31 by
    simpa [missedTriples] using hx)
  exact mem_product.mpr ⟨(mem_filter.mp ha).1, mem_product.mpr ⟨(mem_filter.mp hb).1, (mem_filter.mp hc).1⟩⟩

theorem good_triple_census : goodTriples.card = 6912 := by
  have a : (unitReps 180).card = 48 := by decide +kernel
  have b : (unitReps 7).card = 6 := by decide
  have c : (unitReps 31).card = 30 := by decide
  have e : miss180.card = 18 := by decide +kernel
  have f : miss7.card = 4 := by decide
  have g : miss31.card = 24 := by decide
  rw [goodTriples, card_sdiff_of_subset missed_subset]
  simp [unitTriples, missedTriples, a, b, c, e, f, g]

def encodeResidue (x : ℕ × ℕ × ℕ) : ℕ :=
  (15841 * x.1 + 5580 * x.2.1 + 17640 * x.2.2) % 39060

theorem residue_coordinates (x : ℕ × ℕ × ℕ) :
    encodeResidue x % 180 = x.1 % 180 ∧ encodeResidue x % 7 = x.2.1 % 7 ∧
    encodeResidue x % 31 = x.2.2 % 31 := by
  unfold encodeResidue
  rw [Nat.mod_mod_of_dvd _ (by decide : 180 ∣ 39060), Nat.mod_mod_of_dvd _ (by decide : 7 ∣ 39060),
    Nat.mod_mod_of_dvd _ (by decide : 31 ∣ 39060)]
  have reduce (n a b c : ℕ) (ha : 15841 ≡ a [MOD n]) (hb : 5580 ≡ b [MOD n])
      (hc : 17640 ≡ c [MOD n]) :
      15841 * x.1 + 5580 * x.2.1 + 17640 * x.2.2 ≡ a * x.1 + b * x.2.1 + c * x.2.2 [MOD n] :=
    ((Nat.ModEq.mul_right x.1 ha).add (Nat.ModEq.mul_right x.2.1 hb)).add (Nat.ModEq.mul_right x.2.2 hc)
  exact ⟨by simpa [Nat.ModEq] using reduce 180 1 0 0 (by decide) (by decide) (by decide),
    by simpa [Nat.ModEq] using reduce 7 0 1 0 (by decide) (by decide) (by decide),
    by simpa [Nat.ModEq] using reduce 31 0 0 1 (by decide) (by decide) (by decide)⟩

theorem unit_coordinate_bounds {x : ℕ × ℕ × ℕ} (hx : x ∈ unitTriples) :
    x.1 < 180 ∧ x.2.1 < 7 ∧ x.2.2 < 31 := by
  simpa [unitTriples, unitReps, and_assoc] using
    (show x.1 ∈ range 180 ∧ x.2.1 ∈ range 7 ∧ x.2.2 ∈ range 31 from
      ⟨(mem_filter.mp (mem_product.mp hx).1).1,
        (mem_filter.mp (mem_product.mp (mem_product.mp hx).2).1).1,
        (mem_filter.mp (mem_product.mp (mem_product.mp hx).2).2).1⟩)

def primeLengthResidues : Finset ℕ := goodTriples.image encodeResidue

theorem prime_length_residue_census : primeLengthResidues.card = 6912 := by
  rw [primeLengthResidues, card_image_of_injOn, good_triple_census]
  intro x hx y hy eq
  have bx := unit_coordinate_bounds (mem_sdiff.mp hx).1
  have by' := unit_coordinate_bounds (mem_sdiff.mp hy).1
  obtain ⟨x₀, x₁, x₂⟩ := residue_coordinates x
  obtain ⟨y₀, y₁, y₂⟩ := residue_coordinates y
  rw [eq] at x₀ x₁ x₂
  exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))

#print axioms unitReps
#print axioms miss180
#print axioms miss7
#print axioms miss31
#print axioms unitTriples
#print axioms missedTriples
#print axioms goodTriples
#print axioms encodeResidue
#print axioms primeLengthResidues
#print axioms good_triple_census
#print axioms residue_coordinates
#print axioms unit_coordinate_bounds
#print axioms prime_length_residue_census
end Erdos478.PrimeLengthSieve
