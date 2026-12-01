import Erdos722TenTestProjectiveCharts
import Erdos722EmbeddingSpectrum

/-! Count all injections preserving every block for arbitrary scalar
orders, using the two-pole embedding classification. -/
namespace Erdos722.ScalarGraphTests
open Finset Matrix OnePoint SublinePencils SublineEmbeddings ErasedDirections
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L]

theorem full_iff_two_pencils (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F]
    (ep : E≠⊤) (ec : 2<Fintype.card E) {t s : OnePoint K} (ts : t≠s) (u : OnePoint K ↪ OnePoint L) :
    (∀ B∈design E,B.map u∈design F) ↔ mapsPencil E F u t ∧ mapsPencil E F u s := by
  constructor
  · exact fun all ↦ ⟨fun B h _ ↦ all B h,fun B h _ ↦ all B h⟩
  · intro tests B hb
    obtain ⟨ef,_,g,f,h⟩ := (embedding_two_pencils E E F F ep ep ec ec ts u).mp tests
    have size := ((TwoPunctures.supports_of_order E.subtype B).mp hb).2
    obtain ⟨p,hp⟩ := card_pos.mp (show 0<B.card by omega)
    have send := sends_projective F g (fieldEmbedding f p) _ (field_maps_block E F ef f hb) ((mem_map' _).mpr hp)
    rw [Finset.map_map] at send
    exact (show (fieldEmbedding f).trans (MulAction.toPerm g).toEmbedding=u from
      Function.Embedding.ext fun x ↦ (h x).symm) ▸ send

variable [CharP K 2] [CharP L 2]

theorem full_circle_count (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F]
    (ep : E≠⊤) (ec : 2<Fintype.card E) {d n : ℕ} (sk : Fintype.card K=2^d) (sl : Fintype.card L=2^n) :
    Nat.card {u : OnePoint K ↪ OnePoint L // ∀ B∈design E,B.map u∈design F}=
      if Nat.card E=Nat.card F ∧ d∣n then (2^n+1)*2^n*(2^n-1)*d else 0 := by
  have ne : (∞ : OnePoint K)≠↑(0:K) := by simp
  rw [Nat.card_congr (Equiv.subtypeEquivRight (full_iff_two_pencils E F ep ec ne))]
  simpa only [true_and,and_self_left] using embedding_spectrum E E F F ep ep ec ec 2 2 sk sl ne

end Erdos722.ScalarGraphTests

#print axioms Erdos722.ScalarGraphTests.full_iff_two_pencils
#print axioms Erdos722.ScalarGraphTests.full_circle_count
