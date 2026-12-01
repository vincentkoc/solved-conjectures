import Erdos722EmbeddingSpectrum
import Erdos722LabelledSublinePencils

/-! Two independently labelled point sets in the canonical Steiner
predicate, with a genuine injection between them. -/
namespace Erdos722.SublineEmbeddings
open Matrix OnePoint Finset SublinePencils
variable {K L V W : Type*} [Field K] [Field L] [DecidableEq K] [Fintype K]
variable [DecidableEq L] [Fintype L] [Fintype V] [Fintype W]

def labelledTest (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F]
    (l : V ≃ OnePoint K) (m : W ≃ OnePoint L) (u : V ↪ W) (t : V) : Prop :=
  ∀ B∈Sublines.blocks E.subtype l,t∈B → B.map u∈Sublines.blocks F.subtype m

def chartEmbedding (l : V ≃ OnePoint K) (m : W ≃ OnePoint L) (u : V ↪ W) : OnePoint K ↪ OnePoint L :=
  (l.symm.toEmbedding.trans u).trans m.toEmbedding

theorem labelled_test_iff (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F]
    (l : V ≃ OnePoint K) (m : W ≃ OnePoint L) (u : V ↪ W) (t : V) :
    labelledTest E F l m u t ↔ mapsPencil E F (chartEmbedding l m u) (l t) := by
  have square (B : Finset V) : (B.map u).map m.toEmbedding=
      (B.map l.toEmbedding).map (chartEmbedding l m u) := by
    rw [Finset.map_map,Finset.map_map]
    congr 1
    exact Function.Embedding.ext fun x ↦ by simp [chartEmbedding]
  constructor
  · intro h B hb ht
    let A := B.map l.symm.toEmbedding
    have eq : A.map l.toEmbedding=B := by
      ext p
      obtain ⟨x,rfl⟩ := l.surjective p
      refine (mem_map' _).trans ?_
      simpa only [l.symm_apply_apply] using (show l.symm (l x)∈A ↔ l x∈B from mem_map' _)
    have ha := (labelled_block_iff E l A).mpr (eq.symm ▸ hb)
    have at' : t∈A := (mem_map' l.toEmbedding).mp (show l t∈A.map l.toEmbedding from eq.symm ▸ ht)
    have hm := (labelled_block_iff F m _).mp (h A ha at')
    rwa [square,eq] at hm
  · intro h A ha ht
    apply (labelled_block_iff F m _).mpr
    rw [square]
    exact h _ ((labelled_block_iff E l A).mp ha) ((mem_map' _).mpr ht)

theorem labelled_embedding_criterion
    (E G : Subfield K) (F H : Subfield L) [Fintype E] [Fintype G] [Fintype F] [Fintype H]
    (ep : E≠⊤) (gp : G≠⊤) (ec : 2<Fintype.card E) (gc : 2<Fintype.card G)
    (l : V ≃ OnePoint K) (m : W ≃ OnePoint L) {t s : V} (ts : t≠s) (u : V ↪ W) :
    (Sublines.blocks E.subtype l).IsBlockDesign 3 (Fintype.card E+1) ∧
    (Sublines.blocks G.subtype l).IsBlockDesign 3 (Fintype.card G+1) ∧
    (Sublines.blocks F.subtype m).IsBlockDesign 3 (Fintype.card F+1) ∧
    (Sublines.blocks H.subtype m).IsBlockDesign 3 (Fintype.card H+1) ∧
    (labelledTest E F l m u t ∧ labelledTest G H l m u s ↔
      Nat.card E=Nat.card F ∧ Nat.card G=Nat.card H ∧
        ∃ (g : GL (Fin 2) L) (f : K →+* L),∀ x,m (u x)=g • fieldEmbedding f (l x)) := by
  refine ⟨Sublines.blocks_isBlockDesign _ _,Sublines.blocks_isBlockDesign _ _,
    Sublines.blocks_isBlockDesign _ _,Sublines.blocks_isBlockDesign _ _,?_⟩
  rw [labelled_test_iff,labelled_test_iff,embedding_two_pencils E G F H ep gp ec gc (l.injective.ne ts)]
  constructor
  · rintro ⟨ef,gh,g,f,h⟩
    exact ⟨ef,gh,g,f,fun x ↦ by simpa [chartEmbedding] using h (l x)⟩
  · rintro ⟨ef,gh,g,f,h⟩
    exact ⟨ef,gh,g,f,fun y ↦ by simpa [chartEmbedding] using h (l.symm y)⟩

#print axioms labelledTest
#print axioms chartEmbedding
#print axioms labelled_test_iff
#print axioms labelled_embedding_criterion
end Erdos722.SublineEmbeddings
