import Erdos722PartialPencilCompletion

/-! One independently chosen parallel class may be suppressed at each
of two source poles in the projective subline embedding theorem. -/
namespace Erdos722.ErasedDirections
open Finset Matrix OnePoint SublinePencils SublineEmbeddings
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L]

def chartTest (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F] (a : GL (Fin 2) K)
    (d : K) (u : OnePoint K ↪ OnePoint L) : Prop := partialPencil E F ((MulAction.toPerm a).toEmbedding.trans u) d

theorem chart_test_iff (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F]
    (ep : E≠⊤) (ec : 2<Fintype.card E) (a : GL (Fin 2) K) (d : K) (d0 : d≠0)
    (u : OnePoint K ↪ OnePoint L) : chartTest E F a d u ↔ mapsPencil E F u (a • ∞) := by
  rw [chartTest,partial_pencil_iff E F ep ec _ d d0]
  constructor
  · intro test B hB hp
    let inv : OnePoint K ↪ OnePoint K := (MulAction.toPerm a⁻¹).toEmbedding
    let v := (MulAction.toPerm a).toEmbedding.trans u
    have pre := sends_projective E a⁻¹ (a • ∞) B hB hp
    have inc : ∞∈B.map inv := mem_map.mpr ⟨a • ∞,hp,inv_smul_smul a _⟩
    have pass := test (B.map inv) pre inc
    change (B.map inv).map v∈design F at pass
    have eq : inv.trans v=u := Function.Embedding.ext fun p ↦ congrArg u (smul_inv_smul a p)
    rwa [Finset.map_map,eq] at pass
  · intro test B hB hi
    have h := test _ (sends_projective E a ∞ B hB hi) ((mem_map' (MulAction.toPerm a).toEmbedding).mpr hi)
    simpa only [Finset.map_map] using h

theorem two_erased_directions (E G : Subfield K) (F H : Subfield L)
    [Fintype E] [Fintype G] [Fintype F] [Fintype H] (ep : E≠⊤) (gp : G≠⊤)
    (ec : 2<Fintype.card E) (gc : 2<Fintype.card G) (a b : GL (Fin 2) K)
    (d e : K) (d0 : d≠0) (e0 : e≠0) (poles : a • (∞ : OnePoint K)≠b • ∞)
    (u : OnePoint K ↪ OnePoint L) :
    chartTest E F a d u ∧ chartTest G H b e u ↔ Nat.card E=Nat.card F ∧ Nat.card G=Nat.card H ∧
      ∃ (g : GL (Fin 2) L) (f : K →+* L),∀ p,u p=g • (fieldEmbedding f) p := by
  rw [chart_test_iff E F ep ec a d d0,chart_test_iff G H gp gc b e e0]
  exact embedding_two_pencils E G F H ep gp ec gc poles u

#print axioms chartTest
#print axioms chart_test_iff
#print axioms two_erased_directions
end Erdos722.ErasedDirections
