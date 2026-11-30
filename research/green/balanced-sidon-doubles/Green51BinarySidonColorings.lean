import Green51SidonFlatFamilies

/-! # Simultaneous dimension bounds for the two color classes -/

open scoped Pointwise

open Finset Module Green53BasisHoles
namespace Green51SidonThinning
open scoped Classical
local notation "F" => ZMod 2

theorem flat_partition {n k t : ℕ} (S : Finset (Cube n)) (sidon : unique_pairs S)
    (large : t^2+1<2^k) (room : (S.card+1)*(2*2^(n*(k+1)))<2^t) :
    ∃ A⊆S,A.card=S.card/2 ∧
      maxCosetDim F (Cube n) (↑(A+A):Set _)≤ k ∧
      maxCosetDim F (Cube n) (↑((S\A)+(S\A)):Set _)≤ k := by
  let U := targets k (S+S)
  have bound : (S.card+1)*(2*U.card)<2^t :=
    (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (target_count k (S+S)))).trans_lt room
  obtain ⟨A,sub,card,both⟩ := balanced_partition S U t sidon (fun _ h => (target_inside h).2)
    (fun _ h => (target_inside h).1 ▸ large) bound
  have cap (E : Finset (Cube n)) (inc : E⊆S) (avoid : ∀ T∈U,¬T⊆E+E) :
      maxCosetDim F (Cube n) (↑(E+E):Set _)≤k := by
    apply Green51ExponentialDensityRate.dimension_of_direction_bound
    intro W x inside
    by_contra! dim
    obtain ⟨T,hT,hit⟩ := witness_target (add_subset_add inc inc) W x dim inside
    exact avoid T hT hit
  exact ⟨A,sub,card,cap A sub (fun T h => (both T h).1),cap _ sdiff_subset (fun T h => (both T h).2)⟩

end Green51SidonThinning

#print axioms Green51SidonThinning.flat_partition
