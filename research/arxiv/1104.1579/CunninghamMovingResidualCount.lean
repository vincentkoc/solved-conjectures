import CunninghamPrimitiveResidueClasses
import CunninghamResidualPrimeWitness
import CunninghamClippedSieve

/-! Outside the sieving range the paired-quotient condition is exactly
the disjoint union of the surviving reduced prime progressions. -/
namespace CunninghamChain.PairedFixedDivisor
open Finset PrimeModulusSieve
open scoped Classical
noncomputable section

def movingSeeds (n x z : ℕ) :=
  x.primesLE.filter fun p => ∀ q∈z.primesLE, ¬q∣residual (n+1) p

def classSeeds (n H x z : ℕ) :=
  (primitiveClasses (n+1) H).biUnion fun a => partialSurvivors x H z (smallModulus (n+1) H) a (blocked n)

theorem classSeeds_card (n H x z : ℕ) :
    (classSeeds n H x z).card = ∑ a∈primitiveClasses (n+1) H,
      (partialSurvivors x H z (smallModulus (n+1) H) a (blocked n)).card := by
  apply card_biUnion
  intro a _ b _ ne
  apply disjoint_left.mpr
  intro p ha hb
  have ca := (mem_filter.mp (mem_filter.mp ha).1).2
  have cb := (mem_filter.mp (mem_filter.mp hb).1).2
  exact ne (ca.symm.trans cb)

theorem late_moving_iff {n H x z p : ℕ} (large : n+2 ≤ H) (cut : H≤z) (late : z<p) :
    p∈movingSeeds n x z ↔ p∈classSeeds n H x z := by
  let W := smallModulus (n+1) H
  constructor
  · intro h
    obtain ⟨win,rough⟩ := mem_filter.mp h
    have pp := Nat.prime_of_mem_primesLE win
    have cl := (mem_primitive_classes (n+1) H pp (cut.trans_lt late)).mpr
      (fun q h => rough q (Nat.primesLE_mono cut h))
    refine mem_biUnion.mpr ⟨(p:ZMod W),cl,mem_filter.mpr ⟨mem_filter.mpr ⟨win,rfl⟩,?_⟩⟩
    intro q h bad
    obtain ⟨small,qp⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp h).1
    have lo : H<q := lt_of_not_ge (fun le => (mem_sdiff.mp h).2 (Nat.mem_primesLE.mpr ⟨le,qp⟩))
    exact rough q (mem_sdiff.mp h).1 (residual_dvd_of_blocked qp (by omega) (by omega) pp.pos bad)
  · intro h
    obtain ⟨a,cls,mem⟩ := mem_biUnion.mp h
    obtain ⟨sample,avoids⟩ := mem_filter.mp mem
    obtain ⟨win,eq⟩ := mem_filter.mp sample
    have pp := Nat.prime_of_mem_primesLE win
    have clean := (mem_primitive_classes (n+1) H pp (cut.trans_lt late)).mp (eq ▸ cls)
    refine mem_filter.mpr ⟨win,?_⟩
    intro q h factor
    by_cases low : q≤H
    · exact clean q (Nat.mem_primesLE.mpr ⟨low,Nat.prime_of_mem_primesLE h⟩) factor
    obtain ⟨small,qp⟩ := Nat.mem_primesLE.mp h
    exact avoids q (mem_sdiff.mpr ⟨h,fun hi => low (Nat.mem_primesLE.mp hi).1⟩)
      (blocked_of_dvd n qp (by omega) pp (ne_of_lt (small.trans_lt late)) factor)

theorem moving_count_error {n H x z : ℕ} (large : n+2 ≤ H) (cut : H≤z) :
    |((movingSeeds n x z).card:ℝ)-(classSeeds n H x z).card| ≤ (z:ℝ)+1 := by
  have bound {S T : Finset ℕ} (late : ∀ p, z<p → p∈S → p∈T) : S.card≤T.card+(z+1) := by
    have sub : S ⊆ T ∪ range (z+1) := by
      intro p mem
      by_cases l : z<p
      · exact mem_union_left _ (late p l mem)
      · exact mem_union_right _ (mem_range.mpr (by omega))
    simpa only [card_range] using (card_le_card sub).trans (card_union_le ..)
  have lo := bound (S:=movingSeeds n x z) (fun p late => (late_moving_iff large cut late).mp)
  have hi := bound (T:=movingSeeds n x z) (fun p late => (late_moving_iff large cut late).mpr)
  have upper : ((movingSeeds n x z).card:ℝ) ≤ (classSeeds n H x z).card+((z:ℝ)+1) := by exact_mod_cast lo
  have lower : ((classSeeds n H x z).card:ℝ) ≤ (movingSeeds n x z).card+((z:ℝ)+1) := by exact_mod_cast hi
  rw [abs_le]
  constructor <;> linarith only [upper,lower]

#print axioms late_moving_iff
#print axioms moving_count_error
end
end CunninghamChain.PairedFixedDivisor
