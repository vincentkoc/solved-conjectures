import Erdos722AcceptedEmbeddingParameters
import Erdos722PrimeDegreeEmbeddings

/-! Exact spectrum, including the zero cases. The embeddings may move
both distinguished points and take values in a strictly larger field. -/
namespace Erdos722.SublineEmbeddings
open OnePoint SublinePencils
variable {K L : Type*} [Field K] [Field L]
variable [DecidableEq K] [Fintype K] [DecidableEq L] [Fintype L]

theorem embedding_spectrum
    (E G : Subfield K) (F H : Subfield L) [Fintype E] [Fintype G] [Fintype F] [Fintype H]
    (ep : E≠⊤) (gp : G≠⊤) (ec : 2<Fintype.card E) (gc : 2<Fintype.card G)
    (p q : ℕ) [Fact p.Prime] [Fact q.Prime] [CharP K p] [CharP L q] {d n : ℕ}
    (sk : Fintype.card K=p^d) (sl : Fintype.card L=q^n) {t s : OnePoint K} (ts : t≠s) :
    Nat.card {u : OnePoint K ↪ OnePoint L // mapsPencil E F u t ∧ mapsPencil G H u s}=
      if Nat.card E=Nat.card F ∧ Nat.card G=Nat.card H ∧ p=q ∧ d∣n then
        (q^n+1)*q^n*(q^n-1)*d else 0 := by
  classical
  by_cases sizes : Nat.card E=Nat.card F ∧ Nat.card G=Nat.card H
  · rw [accepted_count E G F H ep gp ec gc sizes.1 sizes.2 ts,prime_degree_hom_count p q sk sl,sl]
    by_cases h : p=q ∧ d∣n
    · rw [if_pos h,if_pos ⟨sizes.1,sizes.2,h⟩]
    · rw [if_neg h,if_neg (fun a ↦ h a.2.2),mul_zero]
  · have : IsEmpty {u : OnePoint K ↪ OnePoint L // mapsPencil E F u t ∧ mapsPencil G H u s} :=
      ⟨fun u ↦ sizes ⟨pencil_orders E F u.2.1,pencil_orders G H u.2.2⟩⟩
    rw [Nat.card_of_isEmpty,if_neg (fun h ↦ sizes ⟨h.1,h.2.1⟩)]

#print axioms embedding_spectrum
end Erdos722.SublineEmbeddings
