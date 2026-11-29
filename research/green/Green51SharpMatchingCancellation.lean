import Green51MatchingTagAssignments

/-! # A star and a single edge attain the two-block cancellation floor -/

open Finset Green51SixBlocks
namespace Green51MatchingFrequency

def starMask (e : Edge) : Bool := decide ((5 : Site) ∈ endpoints e)
def edgeMask (e : Edge) : Bool := decide (e=(0, 0))

private theorem star_count : freq starMask 0=0 ∧ freq starMask (1, 0)=135 := by decide +kernel
private theorem single_count : freq edgeMask 0=324 ∧ freq edgeMask (1, 0)=27 := by decide +kernel

/-- A star in one block and a single edge in another attain the cancellation floor. -/
theorem sharp_cancellation : countPairs (markSum starMask) (markSum edgeMask) 0=10935 := by
  rw [← pair_convolution, four_sum]
  have s (t : Tag) (ht : t ≠ 0) : hist (markSum starMask) t=135 :=
    (freq_eq starMask t).symm.trans ((three_equidistributed starMask t ht).trans star_count.2)
  have e (t : Tag) (ht : t ≠ 0) : hist (markSum edgeMask) t=27 :=
    (freq_eq edgeMask t).symm.trans ((three_equidistributed edgeMask t ht).trans single_count.2)
  have z : hist (markSum starMask) (0, 0)=0 := (freq_eq starMask 0).symm.trans star_count.1
  rw [z, s (0, 1) (by decide), s (1, 0) (by decide), s (1, 1) (by decide),
    e (0 - (0, 1)) (by decide), e (0 - (1, 0)) (by decide), e (0 - (1, 1)) (by decide)]
  norm_num
end Green51MatchingFrequency
#print axioms Green51MatchingFrequency.starMask
#print axioms Green51MatchingFrequency.edgeMask
#print axioms Green51MatchingFrequency.sharp_cancellation
