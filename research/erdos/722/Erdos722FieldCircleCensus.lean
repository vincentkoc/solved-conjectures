import Erdos722BinaryCircleEmbeddingCensus

/-! The two-pencil census also counts full circle embeddings in odd
characteristic and across a pair of potentially different characteristics. -/
namespace Erdos722.QuadraticCircleRigidity
open OnePoint SublinePencils SublineEmbeddings ScalarGraphTests
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [Fintype K] [DecidableEq L] [Fintype L]

theorem field_circle_count (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F]
    (ep : E≠⊤) (ec : 2<Fintype.card E) (p l : ℕ) [Fact p.Prime] [Fact l.Prime] [CharP K p] [CharP L l]
    {d n : ℕ} (sk : Fintype.card K=p^d) (sl : Fintype.card L=l^n) :
    Nat.card {u : OnePoint K ↪ OnePoint L // ∀ B∈design E,B.map u∈design F}=
      if Nat.card E=Nat.card F ∧ p=l ∧ d∣n then (l^n+1)*l^n*(l^n-1)*d else 0 := by
  have ne : (∞ : OnePoint K)≠↑(0:K) := by simp
  rw [Nat.card_congr (Equiv.subtypeEquivRight (full_iff_two_pencils E F ep ec ne))]
  simpa only [and_self_left] using embedding_spectrum E E F F ep ep ec ec p l sk sl ne

end Erdos722.QuadraticCircleRigidity

#print axioms Erdos722.QuadraticCircleRigidity.field_circle_count
