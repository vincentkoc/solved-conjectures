import Erdos722AffineTranslationWeights
import Erdos722SparseFlatIncidences
import Erdos722TranslationPowerSeparation

/-! # Exponential separation of the fixed counts for hyperplanes and smaller flats -/
namespace Erdos722.PathTransport
open Finset QuadSwitch FourPoint BinaryFlats TranslationEstimates
open scoped Classical
noncomputable section

def planeMass (q : ℕ) := fixedMass (2^(q+1)) (2^q)

/-- One hyperplane and its complementary coset both contain h whole blocks.
Every other base block contributes the two-coordinate count. -/
theorem plane_mass_formula (q : ℕ) :
    let h := fourInside (2^q)
    let B := blockNumber (2^(q+1))
    planeMass q=(55296*1536)^h*5760^(B-2*h) := by
  obtain ⟨one,none,size⟩ := hyperplane_profile q
  have two : twoInside (2^(q+1)) (2^q)=blockNumber (2^(q+1))-2*fourInside (2^q) := by omega
  dsimp only
  rw [planeMass,fixedMass,one,none,two,pow_zero,mul_one,mul_pow]
  ring

/-- Every flat of size at most a quarter of the base fixes at most a
2^(-floor(B/32)) fraction of the fillings fixed by a specified hyperplane. -/
theorem small_mass_gap {q : ℕ} (large : 2≤q) {C : Finset (Cube (q+1))}
    (law : Closed C) (small : 4*C.card≤2^(q+1)) :
    2^(blockNumber (2^(q+1))/32)*fixedMass (2^(q+1)) C.card≤planeMass q := by
  apply power_separation
  · exact sparse_power_bound (profile_total law) (small_flat_pairs law small)
  · obtain ⟨one,none,size⟩ := hyperplane_profile q
    rw [planeMass,fixedMass,one,none,pow_zero,mul_one]
    exact dense_power_bound size (hyperplane_blocks_lower large)

theorem smaller_rank_gap {q r : ℕ} (large : 2≤q) (rank : r<q) :
    2^(blockNumber (2^(q+1))/32)*fixedMass (2^(q+1)) (2^r)≤planeMass q := by
  obtain ⟨C,closed,size⟩ := exists_flat_of_rank (d:=q+1) (r:=r) (by omega)
  have small : 4*C.card≤2^(q+1) := by
    rw [size,show 4*2^r=2^(r+2) by ring]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [←size]
  exact small_mass_gap large closed small

#print axioms planeMass
#print axioms plane_mass_formula
#print axioms small_mass_gap
#print axioms smaller_rank_gap
end
end Erdos722.PathTransport
