import Erdos478CollisionRunEvents
import Erdos478OrderedGapWindows

/-! Distinct upper factorial endpoints from a consecutive run of hit lengths.
The finite exceptional cutoff is uniform in the run and its position. -/
namespace Erdos478.CollisionRuns
open Finset GapBands StoppedGaps SplittingDensity
open scoped Classical
noncomputable section

def runLengths (f : Schedule) (a r : ℕ) : Finset Nat.Primes :=
  (range r).image fun j ↦ f (a+j)

theorem run_lengths_card (f : Schedule) {T a r : ℕ} (ord : ordered f T) (le : a+r≤T) :
    (runLengths f a r).card=r := by
  rw [runLengths,card_image_of_injOn,card_range]
  intro i hi j hj eq
  have ii := mem_range.mp hi
  have jj := mem_range.mp hj
  have e := ordered_injective ord le_rfl (mem_range.mpr (by omega : a+i<T))
    (mem_range.mpr (by omega : a+j<T)) eq
  omega

theorem run_lengths_subset (f : Schedule) {T a r : ℕ} (le : a+r≤T) : runLengths f a r⊆window f T := by
  intro k h
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  exact mem_image_of_mem f (mem_range.mpr (by have := mem_range.mp hj;omega))

theorem hit_iff_endpoint (f : Schedule) (p i : ℕ) : 0<endpointHistory f p i ↔
    ∃ j,(f i).val+1≤j ∧ j<p ∧ (j-(f i).val).factorial%p=j.factorial%p := by
  unfold endpointHistory endpoints
  simp only [card_pos,Finset.Nonempty,mem_filter,mem_Ico,and_assoc]

theorem run_deficit (f : Schedule) (T : ℕ) (ord : ordered f T) :
    ∃ B : ℕ,∀ p>B,p.Prime → ∀ a r,a+r≤T → runAt true a r (endpointHistory f p) →
      r≤(joined (runLengths f a r) p).card ∧
      ((Ico 1 p).image (fun j ↦ j.factorial%p)).card+r≤p-1 := by
  obtain ⟨B,hB⟩ := all_subfamilies_exact (window f T)
  refine ⟨B,fun p hp pp a r le run ↦ ?_⟩
  let S := runLengths f a r
  have one (k : Nat.Primes) (hk : k∈S) : 1≤(endpoints k.val p).card := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
    exact (run j (mem_range.mp hj)).mpr rfl
  have lb : r≤(joined S p).card := by
    rw [hB p hp pp S (run_lengths_subset f le)]
    calc
      r=∑ _k∈S,1 := by simp [S,run_lengths_card f ord le]
      _≤_ := sum_le_sum one
  exact ⟨lb,(Nat.add_le_add_left lb _).trans (joined_deficit S p)⟩

#print axioms runLengths
#print axioms run_lengths_card
#print axioms run_lengths_subset
#print axioms hit_iff_endpoint
#print axioms run_deficit
end
end Erdos478.CollisionRuns
