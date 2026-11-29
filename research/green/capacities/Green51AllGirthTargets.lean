import Green51SharedFanoWalks
import Green51FourRelationTargets

/-! # Sharp projective targets at each odd girth -/

namespace Green51SharedRow
open Finset Green53ParityThreshold Green51RetractionBoundary Green51OddSubdivision Green51GirthFrame
open Green51ProjectiveWords Green51FourCuts
open scoped Classical

theorem maps_labels (m a k:ℕ) :
    MapsTo (fun d:directions m a => (d:Space m a)) k ↔ MapsTo (value m a) k := by
  constructor
  · rintro ⟨f,p⟩
    exact ⟨f,fun x j => p x ⟨_,mem_map.mpr ⟨j,mem_univ _,rfl⟩⟩⟩
  · rintro ⟨f,p⟩
    refine ⟨f,fun x d => ?_⟩
    obtain ⟨j,_,eq⟩ := mem_map.mp d.property
    change value m a j=d.val at eq
    simpa [←eq] using p x j

theorem projective_targets (m a k:ℕ) (short:a≤2) (par:Odd (m+1+a)) :
    MapsTo (fun d:directions m a => (d:Space m a)) k ↔ 3*(2*k+1)≤7*(m+1)+3*a := by
  constructor
  · intro maps
    obtain ⟨w,eq⟩ := (maps_iff (value m a) k).mp ((maps_labels m a k).mp maps)
    have upper := cut_bound m a 1 par w (fun x j => by rw [Green51OddWordPaths.one_errors];exact (eq x j).le)
    simpa using upper
  · intro upper
    apply all_smaller (shortest_witness m a par) (exact_nullity m a).le
    rw [witness_size,Nat.odd_iff] at * <;> omega

theorem every_odd_girth {g:ℕ} (hg:3≤g) (odd:Odd g) :
    ∃ m a:ℕ, (directions m a).card=Green51Nullity.rank (directions m a)+4 ∧
      ShortestOddCircuit (directions m a) (witness m a) ∧ (witness m a).card=g ∧
      ∀ k,MapsTo (fun d:directions m a => (d:Space m a)) k ↔ 2*k+1+2*((g/3+2)/3)≤g := by
  let m := g/3-1
  let a := g%3
  have len : 3*(m+1)+a=g := by dsimp [m,a];omega
  have short : a≤2 := by dsimp [a];omega
  have par : Odd (m+1+a) := by rw [Nat.odd_iff] at odd ⊢;omega
  refine ⟨m,a,exact_nullity m a,shortest_witness m a par,(witness_size m a).trans len,fun k =>
    (projective_targets m a k short par).trans ?_⟩
  rw [Nat.odd_iff] at odd
  omega
end Green51SharedRow

#print axioms Green51SharedRow.maps_labels
#print axioms Green51SharedRow.projective_targets
#print axioms Green51SharedRow.every_odd_girth
