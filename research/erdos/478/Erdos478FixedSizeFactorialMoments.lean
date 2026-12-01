import Erdos478FixedSizeRestrictionMoments
import Erdos478RetainedFactorialLayers

/-! Finite formulas for the labelled collision pairs in every
fixed-size restriction of the canonical positive interval. -/
namespace Erdos478.IndexRestrictions
open Finset GapBands

theorem factorial_fixed_size_moments {p H : ℕ} {s : Finset ℕ} (hp : p.Prime) (bound : ∀ k∈s,k≤H)
    (cut : (2*H+2)^(H^2)<p) {m : ℕ} (hm : m≤p-1) (r : ℕ) :
    ∑ J∈powersetCard m (Ico 1 p),(retainedEdges s p J).card.choose r=
      (edges s p).card.choose r*(p-1-2*r).choose (p-1-m) := by
  simpa only [Nat.card_Ico,retainedEdges] using fixed_size_edge_moments (Ico 1 p) (edges s p) endpointsOf
    (fun _ he ↦ (edge_vertices he).1) (fun _ he ↦ (edge_vertices he).2)
    (fun _ he _ hf ne ↦ edge_matching hp bound cut he hf ne) (m:=m) (by rwa [Nat.card_Ico]) r

theorem prime_edge_count {p H : ℕ} (hp : p.Prime) (T : Finset Nat.Primes)
    (bound : ∀ k∈T,k.val≤H) (cut : (2*H+2)^(H^2)<p) :
    (edges (T.image Subtype.val) p).card=(joined T p).card := by
  rw [←prime_joined_edges,card_image_of_injOn]
  exact upper_injective hp (fun k hk ↦ by obtain ⟨i,hi,rfl⟩ := mem_image.mp hk;exact bound i hi) cut

theorem prime_half_restrictions {p H D : ℕ} (hp : p.Prime) (T : Finset Nat.Primes)
    (bound : ∀ k∈T,k.val≤H) (cut : (2*H+2)^(H^2)<p) (many : D≤(joined T p).card) :
    ∀ m≤p-1,p-1≤2*m+1 → layerFailure p m (D/8)≤2*(7/10:ℝ)^(D/8) := by
  intro m hm half
  have bnd (k : ℕ) (hk : k∈T.image Subtype.val) : k≤H := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    exact bound _ hi
  exact eighth_tail hp bnd cut hm half ((show 8*(D/8)≤D by omega).trans (many.trans_eq (prime_edge_count hp T bound cut).symm))

#print axioms factorial_fixed_size_moments
#print axioms prime_edge_count
#print axioms prime_half_restrictions
end Erdos478.IndexRestrictions
