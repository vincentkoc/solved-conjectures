import Erdos722SmallBlockTestFamilies

/-! Testing the selected blocks is equivalent to testing every source
block for the same scalar subfield. The codomain may be larger. -/
namespace Erdos722.ErasedDirections
open Finset Matrix OnePoint SublinePencils SublineEmbeddings
open scoped Classical
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L]

theorem sparse_embedding_iff (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F]
    (ep : E≠⊤) (ec : 2<Fintype.card E) (a b : GL (Fin 2) K) (d e : K) (hd : d≠0) (he : e≠0)
    (poles : a • (∞ : OnePoint K)≠b • ∞) (u : OnePoint K ↪ OnePoint L) :
    (∀ B∈testsAt E a d ∪ testsAt E b e,B.map u∈design F) ↔ ∀ B∈design E,B.map u∈design F := by
  constructor
  · intro test B hb
    obtain ⟨ef,_,g,f,h⟩ := (two_erased_directions E E F F ep ep ec ec a b d e hd he poles u).mp
      ((test_union E F a b d e u).mpr test)
    have size := ((TwoPunctures.supports_of_order E.subtype B).mp hb).2
    obtain ⟨p,hp⟩ := card_pos.mp (show 0<B.card by omega)
    have send := sends_projective F g (fieldEmbedding f p) _ (field_maps_block E F ef f hb) ((mem_map' _).mpr hp)
    rw [Finset.map_map] at send
    exact (show (fieldEmbedding f).trans (MulAction.toPerm g).toEmbedding=u from
      Function.Embedding.ext fun x ↦ (h x).symm) ▸ send
  · intro all B hb
    rcases mem_union.mp hb with ha|hc
    · exact all B (mem_filter.mp ((partition_at E a d B).1.mp ha).1).1
    · exact all B (mem_filter.mp ((partition_at E b e B).1.mp hc).1).1

theorem prescribed_sparse_recognition [CharP K 2] [CharP L 2] {n : ℕ}
    (even : 2∣n) (sk : Fintype.card K=16) (sl : Fintype.card L=2^n) :
    ∃ (E : Subfield K) (F : Subfield L),letI : Fintype E := Fintype.ofFinite E
                                        letI : Fintype F := Fintype.ofFinite F
                                        (design E).IsBlockDesign 3 5 ∧ (design F).IsBlockDesign 3 5 ∧
      ∀ (a b : GL (Fin 2) K),a • (∞ : OnePoint K)≠b • ∞ → ∀ d : K,d≠0 →
        ∀ N : ℕ,N=28 ∨ N=29 → ∃ e : K,e≠0 ∧
          let T := testsAt E a d ∪ testsAt E b e
          T.card=N ∧ (∀ u : OnePoint K ↪ OnePoint L,(∀ B∈T,B.map u∈design F) ↔
            ∀ B∈design E,B.map u∈design F) ∧
            Nat.card {u : OnePoint K ↪ OnePoint L // ∀ B∈T,B.map u∈design F}=
              (if 4∣n then (2^n+1)*2^n*(2^n-1)*4 else 0) := by
  obtain ⟨E,F,se,_,de,df,families⟩ := prescribed_binary_test_families even sk sl
  let : Fintype E := Fintype.ofFinite E
  let : Fintype F := Fintype.ofFinite F
  have ep : E≠⊤ := by
    intro eq
    have size := Nat.card_congr (Subfield.topEquiv (K:=K)).toEquiv
    rw [Nat.card_eq_fintype_card (α:=K),sk,←eq,se] at size
    contradiction
  have ec : 2<Fintype.card E := by rw [←Nat.card_eq_fintype_card,se];decide
  refine ⟨E,F,de,df,?_⟩
  intro a b poles d hd N hN
  obtain ⟨spectrum,count⟩ := families a b poles d hd
  obtain ⟨e,he,size⟩ := (spectrum N).mpr hN
  exact ⟨e,he,size,sparse_embedding_iff E F ep ec a b d e hd he poles,count e he⟩

#print axioms sparse_embedding_iff
#print axioms prescribed_sparse_recognition
end Erdos722.ErasedDirections
