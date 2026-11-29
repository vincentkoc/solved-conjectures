import Erdos478NearestReturnLayers
import Erdos478ExactEndpointCorrection
import Erdos478WindowRepetitions

/-! Least return gaps agree with all fixed-gap factorial collisions beyond an explicit cutoff. -/
namespace Erdos478.ReturnSpectrum
open Finset SplittingDensity LocalSpacing
open scoped Classical
noncomputable section

theorem positive_layer {p k : ℕ} (pos : 0<k) :
    layer p k=endpoints k p \ before p k := by
  ext j
  constructor
  · intro h
    obtain ⟨hit,earlier⟩ := mem_sdiff.mp h
    obtain ⟨i,hi,eq⟩ := mem_biUnion.mp hit
    obtain ⟨ip,ik⟩ := mem_Ico.mp hi
    have same : i=k := by
      by_contra ne
      exact earlier (mem_biUnion.mpr ⟨i,mem_Ico.mpr ⟨ip,by omega⟩,eq⟩)
    exact mem_sdiff.mpr ⟨same ▸ eq,earlier⟩
  · intro h
    obtain ⟨hit,earlier⟩ := mem_sdiff.mp h
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨k,mem_Ico.mpr ⟨pos,by omega⟩,hit⟩,earlier⟩

theorem coefficient_le {p k : ℕ} (hp : p.Prime) : (layer p k).card≤k := by
  rcases k with _|k
  · simp [layer,before]
  let : Fact p.Prime := ⟨hp⟩
  have deg := gap_degree (Nat.succ_pos k)
  have roots := FrobeniusCounts.primeRoots_le deg.monic hp
  rw [deg.natDegree_eq,LocalWitness.endpoint_correction] at roots
  rw [positive_layer (Nat.succ_pos _)]
  exact (card_le_card sdiff_subset).trans (by omega)

theorem fixed_gap_layer {p k : ℕ} (hp : p.Prime) (pos : 0<k) (cut : (k+2)^(k^2)<p) :
    layer p k=endpoints k p := by
  rw [positive_layer pos]
  apply sdiff_eq_left.mpr
  apply disjoint_left.mpr
  intro j hit earlier
  obtain ⟨l,hl,other⟩ := mem_biUnion.mp earlier
  obtain ⟨lp,lk⟩ := mem_Ico.mp hl
  obtain ⟨b,eq⟩ := mem_filter.mp hit
  obtain ⟨c,eq'⟩ := mem_filter.mp other
  obtain ⟨kj,jp⟩ := mem_Ico.mp b
  obtain ⟨lj,_⟩ := mem_Ico.mp c
  have big : j-k+k<p := by omega
  have fst : Repetition p (j-k) k (j-k) j := ⟨le_rfl,by omega,by omega,eq⟩
  have snd : Repetition p (j-k) k (j-l) j := ⟨by omega,by omega,by omega,eq'⟩
  have same := congrArg Prod.fst (unique_repetition hp big cut fst snd)
  dsimp only at same
  omega

#print axioms positive_layer
#print axioms coefficient_le
#print axioms fixed_gap_layer
end
end Erdos478.ReturnSpectrum
