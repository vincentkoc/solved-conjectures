import Erdos722MatchedPairHomogeneity
import Erdos722OrientedSourceCensus
import Erdos722MarkedPoissonComparison

/-! Encode an invariant block by a marked pair with empty second component.
It can then share a winner count and a local switch with genuine exchanged pairs. -/
namespace Erdos722.PrescribedInvolution
open Finset Equiv RegularPacking OddRegularPoisson
open scoped Classical
noncomputable section
variable {X : Type*}

def singleMark : Finset X ↪ Finset X × Finset X := ⟨fun A => (A,∅),fun _ _ e => congrArg Prod.fst e⟩
def markBlocks (D : Finset (Finset X)) := D.map singleMark

theorem mem_mark_blocks {D : Finset (Finset X)} {z : Finset X × Finset X} :
    z∈markBlocks D ↔ z.1∈D ∧ z.2=∅ := by
  constructor
  · rintro h
    obtain ⟨A,mem,rfl⟩ := mem_map.mp h
    exact ⟨mem,rfl⟩
  · rintro ⟨mem,emp⟩
    exact mem_map.mpr ⟨z.1,mem,Prod.ext rfl emp.symm⟩

theorem relabel_single (g : Perm X) (A : Finset X) :
    pairRelabel g (singleMark A)=singleMark (A.map g.toEmbedding) := by
  exact Prod.ext rfl (map_empty _)

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

def mixedSources (D : Finset (Finset G)) := markBlocks D∪orientedSources D
def mixedTargets (s : G) (k : ℕ) := markBlocks (fixedBlocks s k)∪shiftTargets s k

theorem single_wins {s : G} {k : ℕ} (pos : 0<k) (A : Finset G) :
    singleMark A∈mixedTargets s k ↔ A∈fixedBlocks s k := by
  rw [mixedTargets,mem_union,mem_mark_blocks]
  have exc : singleMark A∉shiftTargets s k := by
    intro mem
    obtain ⟨sz,_,im⟩ := mem_shift_targets.mp mem
    have eq := congrArg Finset.card im
    change (∅ : Finset G).card=(A.map _).card at eq
    rw [card_empty,card_map] at eq
    change A.card=k at sz
    omega
  rw [or_iff_left exc]
  exact and_iff_left rfl

theorem pair_wins {s : G} {k : ℕ} (pos : 0<k) (z : Finset G×Finset G) (size : z.2.card=k) :
    z∈mixedTargets s k ↔ z∈shiftTargets s k := by
  have ne : z.2≠∅ := fun e => by rw [e,card_empty] at size; omega
  simp only [mixedTargets,mem_union,mem_mark_blocks,ne,and_false,false_or]

omit [Group G] in
theorem source_partition (D : Finset (Finset G)) (Q : Finset (Finset G×Finset G))
    (sub : Q⊆mixedSources D) : Q=markBlocks (D.filter fun A => singleMark A∈Q)∪
      ((orientedSources D).filter fun z => z∈Q) := by
  ext z
  constructor
  · intro h
    rcases mem_union.mp (sub h) with left|right
    · obtain ⟨A,ha,rfl⟩ := mem_map.mp left
      exact mem_union_left _ (mem_map.mpr ⟨A,mem_filter.mpr ⟨ha,h⟩,rfl⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨right,h⟩)
  · intro h
    rcases mem_union.mp h with left|right
    · obtain ⟨A,ha,rfl⟩ := mem_map.mp left
      exact (mem_filter.mp ha).2
    · exact (mem_filter.mp right).2

omit [Group G] in
theorem mark_disjoint {D P : Finset (Finset G)} {Q : Finset (Finset G×Finset G)} {k : ℕ}
    (pos : 0<k) (uniform : ∀ A∈D,A.card=k) (sub : Q⊆orientedSources D) : Disjoint (markBlocks P) Q := by
  apply disjoint_left.mpr
  intro z hz qz
  have size := uniform z.2 (oriented_source_data D (sub qz)).1.2
  rw [(mem_mark_blocks.mp hz).2,card_empty] at size
  omega

theorem mixed_winner_count {D P : Finset (Finset G)} {Q : Finset (Finset G×Finset G)} {k : ℕ}
    (pos : 0<k) (uniform : ∀ A∈D,A.card=k) (sub : Q⊆orientedSources D) (s : G) (g : Perm G) :
    markedCount (markBlocks P∪Q) (mixedTargets s k) g =
      (P.filter (fun A => A.map g.toEmbedding∈fixedBlocks s k)).card+
        markedCount Q (shiftTargets s k) g := by
  let win := fun z : Finset G×Finset G => pairRelabel g z∈mixedTargets s k
  change ((markBlocks P∪Q).filter win).card=_
  rw [filter_union,card_union_of_disjoint (Disjoint.mono (filter_subset ..) (filter_subset ..)
    (mark_disjoint (P:=P) pos uniform sub))]
  congr 1
  · have eq : (markBlocks P).filter win=markBlocks (P.filter fun A => A.map g.toEmbedding∈fixedBlocks s k) := by
      ext z
      constructor
      · intro h
        obtain ⟨A,ha,rfl⟩ := mem_map.mp (mem_filter.mp h).1
        have hit := (mem_filter.mp h).2
        change pairRelabel g (singleMark A)∈mixedTargets s k at hit
        rw [relabel_single,single_wins pos] at hit
        exact mem_map.mpr ⟨A,mem_filter.mpr ⟨ha,hit⟩,rfl⟩
      · intro h
        obtain ⟨A,ha,rfl⟩ := mem_map.mp h
        refine mem_filter.mpr ⟨mem_map.mpr ⟨A,(mem_filter.mp ha).1,rfl⟩,?_⟩
        change pairRelabel g (singleMark A)∈mixedTargets s k
        rw [relabel_single,single_wins pos]
        exact (mem_filter.mp ha).2
    rw [eq]; exact card_map _
  · apply congrArg Finset.card
    apply filter_congr
    intro z hz
    apply pair_wins pos
    change (z.2.map g.toEmbedding).card=k
    rw [card_map,uniform _ (oriented_source_data D (sub hz)).1.2]

#print axioms singleMark
#print axioms markBlocks
#print axioms mem_mark_blocks
#print axioms relabel_single
#print axioms mixedSources
#print axioms mixedTargets
#print axioms single_wins
#print axioms pair_wins
#print axioms source_partition
#print axioms mark_disjoint
#print axioms mixed_winner_count
end
end Erdos722.PrescribedInvolution
