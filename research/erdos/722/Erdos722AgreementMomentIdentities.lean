import Erdos722OrderedAgreementTuples

/-! The zeroth, first, second and third factorial moments of all
agreement sizes follow from target tuple transitivity. -/
namespace Erdos722.EmbeddingAgreements
open Finset OnePoint
open scoped Classical
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L]
variable (E G : Subfield K) (F H : Subfield L) [Fintype E] [Fintype G] [Fintype F] [Fintype H] (t s : OnePoint K)

theorem neighbor_moment (u : OnePoint K ↪ OnePoint L) {k : ℕ} (hk : k≤3) :
    (∑ j∈range (Fintype.card K+2),neighbors E G F H u t s j*j.descFactorial k)*
      (Fintype.card L+1).descFactorial k=(Fintype.card K+1).descFactorial k*Nat.card (accepted E G F H t s) := by
  classical
  let V := accepted E G F H t s
  let : Fintype V := by unfold V accepted;infer_instance
  let A (v : V) := (agreementPoints u v.val).card
  let R (x : Fin k ↪ OnePoint K) (v : V) := x.trans v.val=x.trans u
  let m := (Fintype.card L+1).descFactorial k
  have rangeA (v : V) : A v∈range (Fintype.card K+2) := by
    have le := card_le_univ (agreementPoints u v.val)
    rw [show Fintype.card (OnePoint K)=Fintype.card K+1 from Fintype.card_option] at le
    exact mem_range.mpr (Nat.lt_succ_of_le le)
  have bin (j : ℕ) : neighbors E G F H u t s j=(univ.filter fun v : V ↦ A v=j).card := by
    rw [neighbors,Nat.card_eq_fintype_card,Fintype.card_subtype]
  have weight (j : ℕ) : neighbors E G F H u t s j*j.descFactorial k=
      ∑ v∈univ.filter (fun v : V ↦ A v=j),(A v).descFactorial k := by
    rw [bin,←Nat.nsmul_eq_mul,←sum_const]
    exact sum_congr rfl fun v hv ↦ congrArg (fun z : ℕ ↦ z.descFactorial k) (mem_filter.mp hv).2.symm
  have grouped : ∑ j∈range (Fintype.card K+2),neighbors E G F H u t s j*j.descFactorial k=
      ∑ v : V,(A v).descFactorial k := by
    simp_rw [weight]
    exact sum_fiberwise_of_maps_to (fun v _ ↦ rangeA v) _
  have row (v : V) : (A v).descFactorial k=∑ x : Fin k ↪ OnePoint K,if R x v then 1 else 0 := by
    rw [←card_filter,←agreement_tuple_count u v.val k]
  have col (x : Fin k ↪ OnePoint K) : (∑ v : V,if R x v then 1 else 0)*m=Nat.card V := by
    rw [←card_filter,←Fintype.card_subtype,←Nat.card_eq_fintype_card,mul_comm]
    exact tuple_fiber_product E G F H t s hk x (x.trans u)
  rw [grouped]
  simp_rw [row]
  rw [sum_comm,sum_mul]
  change (∑ x : Fin k ↪ OnePoint K,(∑ v : V,if R x v then 1 else 0)*m)=_
  simp_rw [col]
  rw [sum_const,card_univ,nsmul_eq_mul,Nat.cast_id,Fintype.card_embedding_eq,Fintype.card_fin,
    show Fintype.card (OnePoint K)=Fintype.card K+1 from Fintype.card_option]

#print axioms neighbor_moment
end Erdos722.EmbeddingAgreements
