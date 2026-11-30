import Erdos722InvolutionMarkedFamilies
import Erdos722PrescribedShiftOverlapCensus

/-! The supports of distinct winning marks form an antichain. A block inside
the support of a winning pair must be one of its two exchanged blocks. -/
namespace Erdos722.PrescribedInvolution
open Finset Equiv RegularPacking OddRegularPoisson
open scoped Classical
noncomputable section
variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

omit [Group G] in
theorem pair_different {D : Finset (Finset G)} {z : Finset G×Finset G} (hz : z∈orientedSources D) :
    z.1≠z.2 := fun e => (Nat.ne_of_lt (mem_filter.mp hz).2) (congrArg blockIndex e)

theorem constituent_not_fixed {D : Finset (Finset G)} {z : Finset G×Finset G} {s : G}
    (order : orderOf s=2) {k : ℕ} (src : z∈orientedSources D) (g : Perm G)
    (target : pairRelabel g z∈shiftTargets s k) :
    z.1.map g.toEmbedding∉fixedBlocks s k ∧ z.2.map g.toEmbedding∉fixedBlocks s k := by
  let A := z.1.map g.toEmbedding
  let B := z.2.map g.toEmbedding
  have step : B=rightImage A s := (mem_shift_targets.mp target).2.2
  have back : rightImage B s=A := step ▸ shift_twice order A
  have ne : A≠B := fun e => pair_different src (map_inj.mp e)
  constructor
  · intro ha
    have eq : rightImage A s=A := (mem_prescribed_fixed.mp ha).2
    exact ne (step.trans eq).symm
  · intro hb
    have eq : rightImage B s=B := (mem_prescribed_fixed.mp hb).2
    exact ne (back.symm.trans eq)

theorem contained_winner_eq {r : ℕ} (rank : 0<r) (D : Finset (Finset G))
    (uniform : ∀ A∈D,A.card=2*r) (thin : ∀ A∈D,∀ B∈D,A≠B → (A∩B).card<r) {s : G}
    (ord : orderOf s=2) (g : Perm G) {y z : Finset G×Finset G}
    (wy : y∈markedWinners (mixedSources D) (mixedTargets s (2*r)) g)
    (wz : z∈markedWinners (mixedSources D) (mixedTargets s (2*r)) g)
    (inside : pairPoints z⊆pairPoints y) : z=y := by
  let k := 2*r
  have pos : 0<k := by dsimp [k];omega
  obtain ⟨sy,ty⟩ := mem_filter.mp wy
  obtain ⟨sz,tz⟩ := mem_filter.mp wz
  rcases mem_union.mp sy with anchor|anchor
  · obtain ⟨A,a,rfl⟩ := mem_map.mp anchor
    have ua : pairPoints (singleMark A)=A := union_empty _
    rw [ua] at inside
    have eq {C} (c : C∈D) (sub : C⊆A) : C=A :=
      eq_of_subset_of_card_le sub ((uniform A a).trans (uniform C c).symm).le
    rcases mem_union.mp sz with only|pair
    · obtain ⟨C,c,rfl⟩ := mem_map.mp only
      have e := eq c ((subset_union_left (s₂:=(∅:Finset G))).trans inside)
      rw [e]
    · obtain ⟨⟨c,f⟩,_,_⟩ := oriented_source_data D pair
      exact False.elim (pair_different pair ((eq c (subset_union_left.trans inside)).trans
        (eq f (subset_union_right.trans inside)).symm))
  · obtain ⟨⟨a,b⟩,_,noRev⟩ := oriented_source_data D anchor
    have split {C} (c : C∈D) (sub : C⊆pairPoints z) : C=y.1 ∨ C=y.2 :=
      contained_block_rigid D uniform thin (by omega) a b c (sub.trans inside)
    rcases mem_union.mp sz with only|pair
    · obtain ⟨C,c,e⟩ := mem_map.mp only
      have ce : C=y.1 ∨ C=y.2 := split c (e ▸ subset_union_left)
      have hit : pairRelabel g (singleMark C)∈mixedTargets s k := e.symm ▸ tz
      rw [relabel_single,single_wins pos] at hit
      have img : pairRelabel g y∈shiftTargets s k := (pair_wins pos _
        (show (y.2.map g.toEmbedding).card=k by rw [card_map,uniform _ b])).mp ty
      obtain ⟨left,right⟩ := constituent_not_fixed ord anchor g img
      exact False.elim (ce.elim (fun eq => left (eq ▸ hit)) (fun eq => right (eq ▸ hit)))
    · obtain ⟨⟨c,f⟩,_,_⟩ := oriented_source_data D pair
      rcases split c subset_union_left with ec|ec <;> rcases split f subset_union_right with ef|ef
      · exact False.elim (pair_different pair (ec.trans ef.symm))
      · exact Prod.ext ec ef
      · exact False.elim (noRev ((show z=y.swap from Prod.ext ec ef) ▸ pair))
      · exact False.elim (pair_different pair (ec.trans ef.symm))

#print axioms pair_different
#print axioms constituent_not_fixed
#print axioms contained_winner_eq
end
end Erdos722.PrescribedInvolution
