import FormalConjectures.GreensOpenProblems.«87»
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! A pinned invariant subset is a disjoint union of complete permutation
orbits, including the singleton orbits. -/

namespace Green87InvariantOrbitBlocks

open Finset Equiv

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def orbit (σ : Perm V) (x : V) : Finset V :=
  open Classical in univ.filter (σ.SameCycle x)

noncomputable def blocks (σ : Perm V) : Finset (Finset V) := univ.image (orbit σ)

theorem mem_orbit {σ : Perm V} {x y : V} : y ∈ orbit σ x ↔ σ.SameCycle x y := by
  classical simp [orbit]

theorem orbit_eq {σ : Perm V} {x y : V} (same : σ.SameCycle x y) : orbit σ x=orbit σ y := by
  ext z
  rw [mem_orbit,mem_orbit]
  exact ⟨fun h => same.symm.trans h,fun h => same.trans h⟩

theorem disjoint_blocks (σ : Perm V) :
    (blocks σ:Set (Finset V)).PairwiseDisjoint id := by
  intro U hU W hW different
  apply disjoint_left.mpr
  intro z hz hw
  obtain ⟨u,_,rfl⟩ := mem_image.mp hU
  obtain ⟨w,_,rfl⟩ := mem_image.mp hW
  exact different (orbit_eq ((mem_orbit.mp hz).trans (mem_orbit.mp hw).symm))

theorem orbit_subset {σ : Perm V} {T : Finset V} (stable : T.image σ=T) {x : V} (hx : x∈T) :
    orbit σ x ⊆ T := by
  intro y hy
  obtain ⟨n,rfl⟩ := (mem_orbit.mp hy).exists_nat_pow_eq
  clear hy
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ',Perm.mul_apply,←stable]
    exact mem_image_of_mem _ ih

theorem invariant_union (σ : Perm V) (F : Finset (Finset V)) (sub : F ⊆ blocks σ) :
    (F.biUnion id).image σ=F.biUnion id := by
  apply eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨U,hU,hx⟩ := mem_biUnion.mp hx
    obtain ⟨u,_,rfl⟩ := mem_image.mp (sub hU)
    exact mem_biUnion.mpr ⟨_,hU,mem_orbit.mpr (Perm.sameCycle_apply_right.mpr (mem_orbit.mp hx))⟩
  · rw [card_image_of_injective _ σ.injective]

theorem iff_subcollection {n k : ℕ} (σ : Perm (Fin n)) :
    Green87.FixesSet σ k ↔ ∃ F ⊆ blocks σ, ∑ U∈F, U.card=k := by
  classical
  constructor
  · rintro ⟨T,sz,stable⟩
    let F := T.image (orbit σ)
    have sub : F ⊆ blocks σ := image_subset_image (subset_univ T)
    have union : F.biUnion id=T := by
      ext x
      constructor
      · intro hx
        obtain ⟨U,hU,hx⟩ := mem_biUnion.mp hx
        obtain ⟨y,hy,rfl⟩ := mem_image.mp hU
        exact orbit_subset stable hy hx
      · intro hx
        exact mem_biUnion.mpr ⟨_,mem_image_of_mem _ hx,mem_orbit.mpr Perm.SameCycle.rfl⟩
    refine ⟨F,sub,?_⟩
    have hsum : (F.biUnion id).card=∑ U∈F,U.card := card_biUnion (fun _ hu _ hv => disjoint_blocks σ (sub hu) (sub hv))
    rw [←hsum,union,sz]
  · rintro ⟨F,sub,sz⟩
    refine ⟨F.biUnion id,?_,invariant_union σ F sub⟩
    have hsum : (F.biUnion id).card=∑ U∈F,U.card := card_biUnion (fun _ hu _ hv => disjoint_blocks σ (sub hu) (sub hv))
    exact hsum.trans sz

end Green87InvariantOrbitBlocks

#print axioms Green87InvariantOrbitBlocks.orbit
#print axioms Green87InvariantOrbitBlocks.blocks
#print axioms Green87InvariantOrbitBlocks.mem_orbit
#print axioms Green87InvariantOrbitBlocks.orbit_eq
#print axioms Green87InvariantOrbitBlocks.disjoint_blocks
#print axioms Green87InvariantOrbitBlocks.orbit_subset
#print axioms Green87InvariantOrbitBlocks.invariant_union
#print axioms Green87InvariantOrbitBlocks.iff_subcollection
