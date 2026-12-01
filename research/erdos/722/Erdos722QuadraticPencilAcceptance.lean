import Erdos722BinaryCircleEmbeddingCensus
import Erdos722PencilAcceptanceRatio

/-! Among permutations passing a full pencil in a quadratic plane,
compute the exact fraction which also preserve all source circles. -/
namespace Erdos722.ScalarGraphTests
open Finset OnePoint SublinePencils SublineEmbeddings
open scoped BigOperators
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K] [CharP K 2]

theorem quadratic_acceptance (E : Subfield K) [Fintype E] {e q : ℕ} (ec : Fintype.card E=q)
    (large : 2<q) (binary : q=2^e) (square : Fintype.card K=q^2) (t : OnePoint K) :
    Nat.card {u : Equiv.Perm (OnePoint K) // ∀ B∈design E,B.map u.toEmbedding∈design E}*(q^2-q)=
      2*Nat.card {u : Equiv.Perm (OnePoint K) // sendsPencil E u t} := by
  have ep : E≠⊤ := by
    intro eq
    have h := Nat.card_congr (Subfield.topEquiv (K:=K)).toEquiv
    rw [←eq,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,ec,square] at h
    nlinarith
  have many : 2<Fintype.card E := ec ▸ large
  have dim : Module.finrank E K=2 := Nat.pow_right_injective (by omega : 2≤q) (by
    have pow := Module.card_eq_pow_finrank (K:=E) (V:=K)
    rwa [ec,square,eq_comm] at pow)
  obtain ⟨s,st⟩ : ∃ s : OnePoint K,s≠t := by
    cases t with
    | infty => exact ⟨↑(0:K),by simp⟩
    | coe x => exact ⟨∞,by simp⟩
  have eq (u : Equiv.Perm (OnePoint K)) := full_iff_two_pencils E E ep many st.symm u.toEmbedding
  rw [Nat.card_congr (Equiv.subtypeEquivRight eq)]
  change Nat.card {u : Equiv.Perm (OnePoint K) // sendsPencil E u t ∧ sendsPencil E u s}*(q^2-q)=
    2*Nat.card {u : Equiv.Perm (OnePoint K) // sendsPencil E u t}
  simpa only [Fin.prod_univ_one,Fin.val_zero,zero_add,pow_one,square,ec] using
    pencil_acceptance_ratio 2 E E ep ep many many (m:=1) (ec.trans binary) dim st.symm

end Erdos722.ScalarGraphTests

#print axioms Erdos722.ScalarGraphTests.quadratic_acceptance
