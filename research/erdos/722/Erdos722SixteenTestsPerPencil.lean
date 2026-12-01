import Erdos722ErasedPencilTestCounts
import Erdos722BinaryFiveBlockEmbeddings

/-! Only sixteen blocks of each prescribed source pencil need testing
in the seventeen-point five-block system, for every binary target. -/
namespace Erdos722.ErasedDirections
open Finset Matrix OnePoint SublinePencils SublineEmbeddings
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L]
variable [CharP K 2] [CharP L 2]

theorem binary_erased_tests {n : ℕ} (even : 2∣n) (sk : Fintype.card K=16) (sl : Fintype.card L=2^n) :
    ∃ (E : Subfield K) (F : Subfield L),letI : Fintype E := Fintype.ofFinite E
                                        letI : Fintype F := Fintype.ofFinite F
                                        Nat.card E=4 ∧ Nat.card F=4 ∧
      (design E).IsBlockDesign 3 5 ∧ (design F).IsBlockDesign 3 5 ∧
      (∀ d : K,d≠0 → (tested E d).card=16 ∧ (omitted E d).card=4) ∧
      ∀ (a b : GL (Fin 2) K) (d e : K),a • (∞ : OnePoint K)≠b • ∞ → d≠0 → e≠0 →
        Nat.card {u : OnePoint K ↪ OnePoint L // chartTest E F a d u ∧ chartTest E F b e u}=
          (if 4∣n then (2^n+1)*2^n*(2^n-1)*4 else 0) := by
  obtain ⟨E,F,se,sf,de,df,all⟩ := five_block_embedding_family even sk sl
  let : Fintype E := Fintype.ofFinite E
  let : Fintype F := Fintype.ofFinite F
  have ep : E≠⊤ := by
    intro eq
    have size := Nat.card_congr (Subfield.topEquiv (K:=K)).toEquiv
    rw [Nat.card_eq_fintype_card (α:=K),sk,←eq,se] at size
    contradiction
  have ec : 2<Fintype.card E := by rw [←Nat.card_eq_fintype_card,se];decide
  refine ⟨E,F,se,sf,de,df,?_,?_⟩
  · intro d d0
    have om := omitted_count E d d0
    have both := tests_and_omissions E d
    rw [sk,se] at om both
    change ((tested E d).card+(omitted E d).card)*6=120 at both
    omega
  · intro a b d e poles d0 e0
    rw [Nat.card_congr (Equiv.subtypeEquivRight (fun u ↦ and_congr
      (chart_test_iff E F ep ec a d d0 u) (chart_test_iff E F ep ec b e e0 u)))]
    exact (all _ _ poles).1

#print axioms binary_erased_tests
end Erdos722.ErasedDirections
