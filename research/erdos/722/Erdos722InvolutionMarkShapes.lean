import Erdos722InvolutionBoundaryMeans
import Erdos722UniformMarkedImageContacts

/-! The single-block and disjoint-pair marks have orbit parameters (k,0,0)
and (k,k,0), respectively. Their orbit means agree with the design censuses. -/
namespace Erdos722.PrescribedInvolution
open Finset Equiv RegularPacking RegularPoisson OddRegularPoisson SparseTarget
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] in
theorem marked_single_count (D T : Finset (Finset X)) (g : Perm X) :
    markedCount (markBlocks D) (markBlocks T) g=(D.filter fun A => A.map g.toEmbedding∈T).card := by
  let hit := fun z : Finset X×Finset X => pairRelabel g z∈markBlocks T
  change ((D.map singleMark).filter hit).card=_
  rw [filter_map,card_map]
  apply congrArg Finset.card
  apply filter_congr
  intro A _
  change pairRelabel g (singleMark A)∈markBlocks T ↔ _
  rw [relabel_single,mem_mark_blocks]
  exact and_iff_left rfl

theorem single_orbit {D : Finset (Finset X)} {k : ℕ} (uniform : ∀ A∈D,A.card=k) :
    markBlocks D⊆disjointOrbit X k 0 := by
  intro z hz
  obtain ⟨a,e⟩ := mem_mark_blocks.mp hz
  exact mem_disjoint_orbit.mpr ⟨uniform _ a,by rw [e,card_empty],by simp [e]⟩

theorem oriented_orbit {D : Finset (Finset X)} {k : ℕ} (uniform : ∀ A∈D,A.card=k) :
    orientedSources D⊆disjointOrbit X k k := by
  intro z hz
  obtain ⟨⟨a,b⟩,apart,_⟩ := oriented_source_data D hz
  exact mem_disjoint_orbit.mpr ⟨uniform _ a,uniform _ b,apart⟩

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem shift_orbit (s : G) (k : ℕ) : shiftTargets s k⊆disjointOrbit G k k := by
  intro z hz
  obtain ⟨a,d,e⟩ := mem_shift_targets.mp hz
  exact mem_disjoint_orbit.mpr ⟨a,by rw [e,rightImage,card_map,a],d⟩

omit [DecidableEq G] in
theorem singles_mean (D : Finset (Finset G)) (s : G) (k : ℕ) :
    markedMean (markBlocks D) (markBlocks (fixedBlocks s k)) k 0 0=singleMean D s k := by
  simp [markedMean,pairOrbitCount,markBlocks,singleMean,blockMean]

theorem count_decomposes {D : Finset (Finset G)} {k : ℕ} (pos : 0<k) (uniform : ∀ A∈D,A.card=k)
    (s : G) (g : Perm G) :
    markedCount (mixedSources D) (mixedTargets s k) g=
      markedCount (markBlocks D) (markBlocks (fixedBlocks s k)) g+markedCount (orientedSources D) (shiftTargets s k) g := by
  rw [marked_single_count]
  exact mixed_winner_count pos uniform (Subset.rfl) s g

#print axioms marked_single_count
#print axioms single_orbit
#print axioms oriented_orbit
#print axioms shift_orbit
#print axioms singles_mean
#print axioms count_decomposes
end
end Erdos722.PrescribedInvolution
