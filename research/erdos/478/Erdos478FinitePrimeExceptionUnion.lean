import Erdos478JointSpacingDensity

/-! Finite unions of relative-density-zero prime events have relative density zero. -/
namespace Erdos478.SparseCoordinates
open Finset Filter Topology PrimeSpacing
open scoped Classical
noncomputable section

theorem finite_prime_exception_union {ι : Type*} [Fintype ι] (P : ι → ℕ → Prop)
    (van : ∀ i,Tendsto (fun X => primeFraction X (P i)) atTop (𝓝 0)) :
    Tendsto (fun X => primeFraction X (fun p => ∃ i,P i p)) atTop (𝓝 0) := by
  have lim : Tendsto (fun X => ∑ i,primeFraction X (P i)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (s:=univ) (fun i _ => van i)
  apply squeeze_zero (fun X => by unfold primeFraction;positivity) _ lim
  intro X
  let A (i : ι) := (Nat.primesLE X).filter (P i)
  have cov : ((Nat.primesLE X).filter fun p => ∃ i,P i p)⊆univ.biUnion A := by
    intro p hp
    obtain ⟨inX,i,hi⟩ := mem_filter.mp hp
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_filter.mpr ⟨inX,hi⟩⟩
  have count := (card_le_card cov).trans (card_biUnion_le (s:=univ) (t:=A))
  unfold primeFraction
  rw [←sum_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [←Nat.cast_sum]
  apply Nat.cast_le.mpr
  convert count using 1 <;> try rfl
  congr 1
  ext p
  simp

#print axioms finite_prime_exception_union
end
end Erdos478.SparseCoordinates
