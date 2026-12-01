import Erdos722AgreementMomentIdentities

/-! The first three moments determine the three small agreement bins
after the Steiner subline counts have determined the larger bins. -/
namespace Erdos722.EmbeddingAgreements
open Finset OnePoint SublinePencils SublineEmbeddings
open scoped Classical
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L]
variable (E G : Subfield K) (F H : Subfield L) [Fintype E] [Fintype G] [Fintype F] [Fintype H]
variable (t s : OnePoint K) (u : OnePoint K ↪ OnePoint L)

def largeMoment (q : ℕ) (N : ℕ → ℕ) (k : ℕ) := ∑ j∈range (q-1),N (3+j)*(3+j).descFactorial k

theorem small_agreement_equations :
    let q := Fintype.card K
    let Q := Fintype.card L
    let N := neighbors E G F H u t s
    let V := Nat.card (accepted E G F H t s)
    (N 0+N 1+N 2+largeMoment q N 0=V) ∧
    ((N 1+2*N 2+largeMoment q N 1)*(Q+1)=(q+1)*V) ∧
    ((2*N 2+largeMoment q N 2)*((Q+1)*Q)=(q+1)*q*V) := by
  let N := neighbors E G F H u t s
  let q := Fintype.card K
  have hq : 1≤q := (Fintype.one_lt_card (α:=K)).le
  have split (k : ℕ) : (∑ j∈range (q+2),N j*j.descFactorial k)=
      N 0*(0:ℕ).descFactorial k+N 1*(1:ℕ).descFactorial k+N 2*(2:ℕ).descFactorial k+largeMoment q N k := by
    rw [show q+2=3+(q-1) by omega,sum_range_add]
    simp [sum_range_succ,largeMoment]
  have m0 := neighbor_moment E G F H t s u (k:=0) (by decide)
  have m1 := neighbor_moment E G F H t s u (k:=1) (by decide)
  have m2 := neighbor_moment E G F H t s u (k:=2) (by decide)
  rw [split] at m0 m1 m2
  dsimp only
  refine ⟨?_,?_,?_⟩
  · simpa only [Nat.descFactorial_zero,mul_one,one_mul] using m0
  · simpa [Nat.descFactorial_succ,N,mul_comm 2] using m1
  · simp [Nat.descFactorial_succ,N,q] at m2 ⊢
    nlinarith only [m2]

variable (ep : E≠⊤) (gp : G≠⊤) (ec : 2<Fintype.card E) (gc : 2<Fintype.card G)
variable (ts : t≠s) (hu : mapsPencil E F u t ∧ mapsPencil G H u s)
include ep gp ec gc ts hu in
theorem impossible_neighbor_order {j : ℕ} (large : 2<j) (no : ∀ U : Subfield K,Nat.card U+1≠j) :
    neighbors E G F H u t s j=0 := by
  by_contra h
  obtain ⟨⟨v,hv⟩⟩ := (Nat.card_pos_iff.mp (Nat.pos_of_ne_zero h)).1
  have loc : 2<(agreementPoints u v.val).card := hv ▸ large
  obtain ⟨a,U,eq⟩ := three_agreements_subline E G F H ep gp ec gc ts u v.val hu v.prop loc
  exact no U ((line_size a U).symm.trans ((congrArg Finset.card eq).symm.trans hv))

#print axioms largeMoment
#print axioms small_agreement_equations
#print axioms impossible_neighbor_order
end Erdos722.EmbeddingAgreements
