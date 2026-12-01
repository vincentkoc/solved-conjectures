import Erdos478MatchingRetentionPolynomial
import Erdos478ShortCollisionMatchings
import Erdos478DistinctBandEndpoints

/-! Surviving short edges count distinct repetitions on the retained
indices. The vertex set is the interval from the host conjecture. -/
namespace Erdos478.IndexRestrictions
open Finset GapBands SplittingDensity
variable {p H : ℕ} {s : Finset ℕ}

theorem prime_joined_edges (T : Finset Nat.Primes) (p : ℕ) :
    (edges (T.image Subtype.val) p).image Prod.snd=joined T p := by
  ext j
  constructor
  · rintro hj
    obtain ⟨⟨i,j⟩,he,rfl⟩ := mem_image.mp hj
    obtain ⟨ip,ij,jp,len,eq⟩ := mem_edges.mp he
    obtain ⟨k,hk,d⟩ := mem_image.mp len
    exact mem_biUnion.mpr ⟨k,hk,mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,jp⟩,by rwa [show j-k.val=i by omega]⟩⟩
  · intro hj
    obtain ⟨k,hk,he⟩ := mem_biUnion.mp hj
    obtain ⟨hl,jp⟩ := mem_Ico.mp (mem_filter.mp he).1
    have pos := k.property.pos
    refine mem_image.mpr ⟨(j-k.val,j),mem_edges.mpr ⟨by omega,by omega,jp,?_,(mem_filter.mp he).2⟩,rfl⟩
    exact mem_image.mpr ⟨k,hk,by omega⟩

variable (hp : p.Prime) (bound : ∀ k∈s,k≤H) (cut : (2*H+2)^(H^2)<p)
include hp bound cut in
theorem upper_injective : Set.InjOn Prod.snd (↑(edges s p) : Set (ℕ×ℕ)) := by
  intro e he f hf eq
  by_contra ne
  have dis := edge_matching hp bound cut he hf ne
  exact disjoint_left.mp dis (show e.2∈endpointsOf e by simp [endpointsOf])
    (show e.2∈endpointsOf f by rw [eq];simp [endpointsOf])

def retainedEdges (s : Finset ℕ) (p : ℕ) (J : Finset ℕ) := surviving (edges s p) endpointsOf J

include hp bound cut in
theorem retained_deficit (J : Finset ℕ) :
    (J.image (fun i ↦ i.factorial%p)).card+(retainedEdges s p J).card≤J.card := by
  let A := retainedEdges s p J
  let U := A.image Prod.snd
  have sub {e : ℕ×ℕ} (he : e∈A) : e∈edges s p ∧ endpointsOf e⊆J := mem_filter.mp he
  have inc : U⊆J := by
    intro i hi
    obtain ⟨e,he,rfl⟩ := mem_image.mp hi
    exact (sub he).2 (by simp [endpointsOf])
  have size : U.card=A.card := card_image_of_injOn ((upper_injective hp bound cut).mono (fun _ he ↦ (sub he).1))
  let f (i : ℕ) := i.factorial%p
  have cover : J.image f⊆(J\U).image f := by
    intro y hy
    let test (i : ℕ) := i∈J ∧ f i=y
    have hit : ∃ i,test i := mem_image.mp hy
    obtain ⟨hm,hy'⟩ := Nat.find_spec hit
    refine mem_image.mpr ⟨_,mem_sdiff.mpr ⟨hm,?_⟩,hy'⟩
    intro h
    obtain ⟨⟨i,j⟩,he,eq⟩ := mem_image.mp h
    obtain ⟨_,ij,_,_,same⟩ := mem_edges.mp (sub he).1
    have ij' : i<Nat.find hit := ij.trans_eq eq
    exact Nat.find_min hit ij' ⟨(sub he).2 (by simp [endpointsOf]),same.trans ((congrArg f eq).trans hy')⟩
  have h := (card_le_card cover).trans card_image_le
  rw [card_sdiff_of_subset inc,size] at h
  have le := card_le_card inc
  rw [size] at le
  change (J.image f).card+A.card≤J.card
  omega

include hp bound cut in
theorem factorial_restriction_pgf {R : Type*} [CommRing R] (u z : R) :
    ∑ J∈(Ico 1 p).powerset,subsetWeight (Ico 1 p) J u (1-u)*z^(retainedEdges s p J).card=
      (1-u^2+u^2*z)^(edges s p).card :=
  retention_pgf _ _ endpointsOf (fun _ he ↦ (edge_vertices he).1) (fun _ he ↦ (edge_vertices he).2)
    (fun _ he _ hf ne ↦ edge_matching hp bound cut he hf ne) u z

#print axioms prime_joined_edges
#print axioms upper_injective
#print axioms retainedEdges
#print axioms retained_deficit
#print axioms factorial_restriction_pgf
end Erdos478.IndexRestrictions
