import Erdos478CertifiedPoissonSchedule
import Erdos478DistinctBandEndpoints

/-! The unions in the explicit prime schedule use exactly the repeated
factorial indices in the pinned interval. -/

namespace Erdos478.FrobeniusCertificates
open Finset StoppedGaps SplittingDensity GapBands

def repeatedIndex (p j : ℕ) : Prop :=
  ∃ k : ℕ,k.Prime ∧ 23≤k ∧ k≤79 ∧ k+1≤j ∧ j<p ∧
    (j-k).factorial%p=j.factorial%p

theorem mem_interval_endpoints (p j : ℕ) :
    j∈joined (window intervalSchedule 14) p ↔ repeatedIndex p j := by
  simp only [joined,window,mem_biUnion,mem_image,mem_range,endpoints,mem_filter,Finset.mem_Ico]
  constructor
  · rintro ⟨w,⟨i,hi,rfl⟩,⟨lo,up⟩,eq⟩
    obtain ⟨lb,ub⟩ := interval_bounds i hi
    exact ⟨_,(intervalSchedule i).property,lb,ub,lo,up,eq⟩
  · rintro ⟨k,pk,lb,ub,lo,up,eq⟩
    obtain ⟨i,hi,ki⟩ := (interval_covers k).mpr ⟨pk,lb,ub⟩
    exact ⟨intervalSchedule i,⟨i,hi,rfl⟩,ki ▸ ⟨⟨lo,up⟩,eq⟩⟩

theorem no_interval_collision (p : ℕ) :
    (joined (window intervalSchedule 14) p).card=0 ↔ ∀ j,¬repeatedIndex p j := by
  rw [card_eq_zero,eq_empty_iff_forall_notMem]
  simp only [mem_interval_endpoints]

#print axioms mem_interval_endpoints
#print axioms no_interval_collision
end Erdos478.FrobeniusCertificates
