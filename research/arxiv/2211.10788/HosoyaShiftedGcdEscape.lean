import HosoyaShiftedGcdTruncation

/-! Finite mismatch bound for clipping every empirical gcd at one factorial. -/
namespace Arxiv.«2211.10788».ShiftedGcdLaw
open Finset ShiftedPrimeTails
open scoped Classical
noncomputable section

def powerSeeds (x c M : ℕ) := x.primesLE.filter fun p => M∣p+c

def mismatches (x j c r d : ℕ) :=
  x.primesLE.filter fun p => clipped j.factorial c r d p≠value c r d p

theorem mismatch_count (x B e j c r d : ℕ) (cover : B^e≤j) :
    (mismatches x j c r d).card ≤ tailCount x c r d B+
      ∑ q∈B.primesLE,(powerSeeds x c (q^e)).card := by
  let L := x.primesLE.filter fun p => ((commonPrimes c r d p).filter (B≤·)).Nonempty
  have lg : L.card≤tailCount x c r d B := by
    unfold tailCount
    calc
      _ = ∑ _p∈L,1 := by simp
      _ ≤ ∑ p∈L,((commonPrimes c r d p).filter (B≤·)).card := sum_le_sum
        fun p hp => card_pos.mpr (mem_filter.mp hp).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by intros;omega)
  have sub : mismatches x j c r d⊆L∪B.primesLE.biUnion (fun q => powerSeeds x c (q^e)) := by
    intro p hp
    obtain ⟨px,fail⟩ := mem_filter.mp hp
    rcases clipping_obstruction (Nat.mem_primesLE.mp px).2 cover fail with ⟨q,hq,high⟩|⟨q,hq,dv⟩
    · exact mem_union_left _ (mem_filter.mpr ⟨px,q,mem_filter.mpr ⟨hq,high⟩⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨px,dv⟩⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add lg card_biUnion_le))

#print axioms mismatch_count
end
end Arxiv.«2211.10788».ShiftedGcdLaw
