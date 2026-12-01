import Erdos722AgreementTupleFibers

/-! Two counts of the same ordered tuple, over all target tuples and
over subsets of the agreement points of one pair of injections. -/
namespace Erdos722.EmbeddingAgreements
open Finset Matrix OnePoint
open scoped Classical
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L]
variable (E G : Subfield K) (F H : Subfield L) [Fintype E] [Fintype G] [Fintype F] [Fintype H] (t s : OnePoint K)

theorem tuple_fiber_product {k : ℕ} (hk : k≤3) (x : Fin k ↪ OnePoint K) (y : Fin k ↪ OnePoint L) :
    ((Fintype.card L+1).descFactorial k)*Nat.card (tupleFiber E G F H t s x y)=Nat.card (accepted E G F H t s) := by
  classical
  let V := accepted E G F H t s
  let ev (v : V) := x.trans v.val
  let : Fintype V := by unfold V accepted;infer_instance
  have h := Nat.card_congr (Equiv.sigmaFiberEquiv ev)
  rw [Nat.card_sigma] at h
  have step (z : Fin k ↪ OnePoint L) : Nat.card {v : V // ev v=z}=Nat.card (tupleFiber E G F H t s x y) :=
    tuple_fiber_equinumerous E G F H t s hk x z y
  simp_rw [step] at h
  simpa only [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_embedding_eq,Fintype.card_fin,
    show Fintype.card (OnePoint L)=Fintype.card L+1 from Fintype.card_option] using h

omit [Fintype L] [Field K] [Field L] [DecidableEq K] [DecidableEq L] in
def tuplesOfAgreement (u v : OnePoint K ↪ OnePoint L) (k : ℕ) :
    {x : Fin k ↪ OnePoint K // x.trans v=x.trans u} ≃ (Fin k ↪ ↥(agreementPoints u v)) where
  toFun x := ⟨fun i ↦ ⟨x.val i,mem_filter.mpr ⟨mem_univ _,(DFunLike.congr_fun x.prop i).symm⟩⟩,
    fun _ _ eq ↦ x.val.injective (congrArg Subtype.val eq)⟩
  invFun x := ⟨x.trans (Function.Embedding.subtype _),Function.Embedding.ext
    (fun i ↦ (mem_filter.mp (x i).property).2.symm)⟩
  left_inv _ := rfl
  right_inv _ := Function.Embedding.ext fun _ ↦ rfl

omit [Fintype L] [Field K] [Field L] [DecidableEq K] [DecidableEq L] in
theorem agreement_tuple_count (u v : OnePoint K ↪ OnePoint L) (k : ℕ) :
    (univ.filter fun x : Fin k ↪ OnePoint K ↦ x.trans v=x.trans u).card=(agreementPoints u v).card.descFactorial k := by
  rw [←Fintype.card_subtype,←Nat.card_eq_fintype_card,Nat.card_congr (tuplesOfAgreement u v k),
    Nat.card_eq_fintype_card,Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_coe]

#print axioms tuple_fiber_product
#print axioms tuplesOfAgreement
#print axioms agreement_tuple_count
end Erdos722.EmbeddingAgreements
