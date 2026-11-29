import Erdos722TransportedRefinements
import Mathlib.Tactic

/-! # Maximal separated families and overlaps under arbitrary permutations of the points -/
namespace Erdos722.RefinementPacking
open Finset BlockRefinements
noncomputable section

/-- A maximal family avoiding the other members' balls covers the whole space by its balls. -/
theorem maximal_cover {A : Type*} [Fintype A] [DecidableEq A] (ball : A → Finset A)
    (self : ∀ a,a∈ball a) (symm : ∀ a b,a∈ball b → b∈ball a) :
    ∃ W : Finset A,(∀ a∈W,∀ b∈W,a≠b → a∉ball b) ∧ W.biUnion ball=univ := by
  classical
  let Good (W : Finset A) := ∀ a∈W,∀ b∈W,a≠b → a∉ball b
  let S := (univ : Finset (Finset A)).filter Good
  have empty : (∅ : Finset A)∈S := mem_filter.mpr ⟨mem_univ _,by simp [Good]⟩
  obtain ⟨W,hW,maximal⟩ := S.exists_max_image card ⟨∅,empty⟩
  have good := (mem_filter.mp hW).2
  refine ⟨W,good,eq_univ_of_forall fun x => ?_⟩
  by_contra hx
  have far (a : A) (ha : a∈W) : x∉ball a := fun bad => hx (mem_biUnion.mpr ⟨a,ha,bad⟩)
  have fresh : x∉W := fun h => far x h (self x)
  have more : insert x W∈S := by
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    intro a ha b hb ne
    rcases mem_insert.mp ha with ax | aw
    · subst a
      exact far b ((mem_insert.mp hb).resolve_left ne.symm)
    · rcases mem_insert.mp hb with bx | bw
      · subst b
        exact fun h => far a aw (symm a x h)
      · exact good a aw b bw ne
  have lim := maximal _ more
  rw [card_insert_of_notMem fresh] at lim
  omega

variable {V : Type*}

def relabel (g : Equiv.Perm V) (D : Finset (Finset V)) := D.map g.finsetCongr.toEmbedding

theorem relabel_eq (g : Equiv.Perm V) (D : Finset (Finset V)) :
    relabel g D=transport g.toEmbedding D := rfl

theorem relabel_design [Fintype V] {D : Finset (Finset V)} {t k : ℕ} (h : D.IsBlockDesign t k)
    (g : Equiv.Perm V) : (relabel g D).IsBlockDesign t k := by
  have e : (univ : Finset V).map g.toEmbedding=univ := by simp
  have loc := transport_local g.toEmbedding h
  rw [e] at loc
  exact ⟨fun C hc => (loc.1 C hc).2,fun C hC => loc.2 C (subset_univ _) hC⟩

theorem common_relabel [DecidableEq V] (A B : Finset (Finset V)) (g : Equiv.Perm V) :
    (A ∩ relabel g B).card = (B ∩ relabel g.symm A).card := by
  let e := g.finsetCongr
  have back : relabel g.symm (relabel g B)=B := by
    change (B.map e.toEmbedding).map e.symm.toEmbedding=B
    ext C
    simp only [mem_map_equiv,Equiv.symm_symm,Equiv.symm_apply_apply]
  calc _ = (relabel g.symm (A ∩ relabel g B)).card := (card_map ..).symm
       _ = _ := by
         change ((A ∩ relabel g B).map g.symm.finsetCongr.toEmbedding).card=_
         rw [map_inter]
         change (relabel g.symm A ∩ relabel g.symm (relabel g B)).card=_
         rw [back,inter_comm]

#print axioms maximal_cover
#print axioms common_relabel
end
end Erdos722.RefinementPacking
