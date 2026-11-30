import Erdos722InvolutionConjugacy
import Erdos722InvolutionMarkShapes
import Erdos722IntersectingInvolutionCost

/-! Zero invariant and disjoint-exchange counts characterize a disjoint copy
except when two distinct intersecting blocks are exchanged. -/
namespace Erdos722.PrescribedInvolution
open Finset Equiv RegularPacking OddRegularPoisson HigherRegularPacking
open scoped Classical
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

omit [Group G] in
theorem disjoint_mark_exists {D : Finset (Finset G)} {A B : Finset G} (a : A∈D) (b : B∈D)
    (ne : A≠B) (disj : Disjoint A B) :
    (A,B)∈orientedSources D ∨ (B,A)∈orientedSources D := by
  have idx : blockIndex A≠blockIndex B := fun e => ne (block_index_injective e)
  rcases lt_or_gt_of_ne idx with h|h
  · exact Or.inl (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨a,b⟩,disj⟩,h⟩)
  · exact Or.inr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨b,a⟩,disj.symm⟩,h⟩)

theorem avoids_no_winner {D : Finset (Finset G)} {k : ℕ} (pos : 0<k)
    (uniform : ∀ A∈D,A.card=k) (s : G) (g : Perm G) (free : avoids D (Equiv.mulRight s) g) :
    markedCount (mixedSources D) (mixedTargets s k) g=0 := by
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro z hz
  obtain ⟨src,win⟩ := mem_filter.mp hz
  rcases mem_union.mp src with one|two
  · obtain ⟨A,a,rfl⟩ := mem_map.mp one
    change pairRelabel g (singleMark A)∈mixedTargets s k at win
    rw [relabel_single,single_wins pos] at win
    exact free A a A a (mem_prescribed_fixed.mp win).2
  · obtain ⟨⟨a,b⟩,_,_⟩ := oriented_source_data D two
    have hit := (pair_wins pos _ (show (z.2.map g.toEmbedding).card=k by rw [card_map,uniform _ b])).mp win
    exact free z.1 a z.2 b (mem_shift_targets.mp hit).2.2.symm

theorem no_winner_obstruction {D : Finset (Finset G)} {r k : ℕ} (pos : 0<k)
    (uniform : ∀ A∈D,A.card=k) (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r)
    {s : G} (ord : orderOf s=2) (g : Perm G) (zero : markedCount (mixedSources D) (mixedTargets s k) g=0)
    (bad : ¬avoids D (Equiv.mulRight s) g) :
    ∃ i∈Ico 1 r,∃ z∈rankPairs D i,pairRelabel g z∈overlapTargets s k i := by
  classical
  unfold avoids at bad
  push Not at bad
  obtain ⟨A,a,B,b,hit⟩ := bad
  have step : rightImage (A.map g.toEmbedding) s=B.map g.toEmbedding := hit
  have empty : markedWinners (mixedSources D) (mixedTargets s k) g=∅ := card_eq_zero.mp zero
  have no {z : Finset G×Finset G} (src : z∈mixedSources D) (dst : pairRelabel g z∈mixedTargets s k) : False := by
    exact notMem_empty z (empty ▸ (show z∈markedWinners _ _ g from mem_filter.mpr ⟨src,dst⟩))
  have ne : A≠B := by
    rintro rfl
    apply no (z:=singleMark A) (mem_union_left _ (mem_map.mpr ⟨A,a,rfl⟩))
    rw [relabel_single,single_wins pos,mem_prescribed_fixed,card_map,uniform A a]
    exact ⟨rfl,step⟩
  have meet : ¬Disjoint A B := by
    intro disj
    have forward {C F : Finset G} (c : C∈D) (_f : F∈D) (d : Disjoint C F) (pair : (C,F)∈orientedSources D)
        (e : rightImage (C.map g.toEmbedding) s=F.map g.toEmbedding) : False := by
      apply no (z:=(C,F)) (mem_union_right _ pair)
      apply mem_union_right
      apply mem_shift_targets.mpr
      exact ⟨(card_map _).trans (uniform C c),((Finset.disjoint_map g.toEmbedding).mpr d),e.symm⟩
    rcases disjoint_mark_exists a b ne disj with f|rev
    · exact forward a b disj f step
    · exact forward b a disj.symm rev (step ▸ shift_twice ord (A.map g.toEmbedding))
  let i := (B∩A).card
  refine ⟨i,mem_Ico.mpr ⟨card_pos.mpr (not_disjoint_iff_nonempty_inter.mp (fun h => meet h.symm)),
    thin B b A a ne.symm⟩,(A,B),mem_filter.mpr ⟨mem_product.mpr ⟨a,b⟩,rfl⟩,?_⟩
  apply mem_filter.mpr
  refine ⟨mem_univ _,(card_map _).trans (uniform A a),step.symm,?_⟩
  change ((A.map g.toEmbedding)∩(B.map g.toEmbedding)).card=(B∩A).card
  rw [←map_inter,card_map,inter_comm]

#print axioms disjoint_mark_exists
#print axioms avoids_no_winner
#print axioms no_winner_obstruction
end
end Erdos722.PrescribedInvolution
