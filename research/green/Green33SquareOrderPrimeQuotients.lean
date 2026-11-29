import Mathlib

/-! Peel a subgroup of prime order from a finite abelian group.
Iterating supplies a quotient of any cardinality dividing the group order. -/
namespace Green33SquareOrder
noncomputable section
open Finset
open scoped Classical

theorem prime_kernel {G:Type} [AddCommGroup G] [Fintype G] (p:ℕ) [Fact p.Prime]
    (dv:p∣Fintype.card G):∃ S:AddSubgroup G,Nat.card S=p ∧ ∀ x∈S,p • x=0:=by
  obtain ⟨u,hu⟩:=exists_prime_addOrderOf_dvd_card p dv
  refine ⟨AddSubgroup.zmultiples u,by rwa [Nat.card_zmultiples],?_⟩
  intro x hx
  obtain ⟨z,rfl⟩:=hx
  change p • (z • u)=0
  rw [smul_comm,←hu,addOrderOf_nsmul_eq_zero,zsmul_zero]

theorem quotient_of_size (N:ℕ) (G:Type) [AddCommGroup G] [Fintype G] (dv:N∣Fintype.card G):
    ∃ S:AddSubgroup G,Nat.card (G⧸S)=N:=by
  classical
  suffices aux:∀ d:ℕ,∀ (A:Type) [AddCommGroup A] [Fintype A],Fintype.card A=N*d →
      ∃ S:AddSubgroup A,Nat.card (A⧸S)=N by
    obtain ⟨d,hd⟩:=dv;exact aux d G hd
  intro d;induction d using Nat.strong_induction_on with
  | h d ih=>
    intro A _ _ size
    have dp:0<d:=by
      have pos:=Fintype.card_pos (α:=A)
      by_contra! zero
      simp [show d=0 by omega] at size
    by_cases one:d=1
    · refine ⟨⊥,?_⟩
      have ct:=AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (⊥:AddSubgroup A)
      have ca:Nat.card A=N:=by simpa only [Nat.card_eq_fintype_card,one,mul_one] using size
      simpa only [AddSubgroup.card_bot,mul_one,ca] using ct.symm
    obtain ⟨p,prime,pd⟩:=Nat.exists_prime_and_dvd one
    let _ : Fact p.Prime:=⟨prime⟩
    obtain ⟨S,card,_⟩:=prime_kernel (G:=A) p (size ▸ pd.trans (dvd_mul_left d N))
    let B:=A⧸S
    let _ : Fintype B:=Fintype.ofFinite B
    let π:=QuotientAddGroup.mk' S
    have ct:=AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup S
    rw [card,Nat.card_eq_fintype_card,size] at ct
    have smaller:d/p<d:=Nat.div_lt_self dp prime.one_lt
    have deg:Fintype.card B=N*(d/p):=by
      apply Nat.eq_of_mul_eq_mul_right prime.pos
      rw [Nat.mul_assoc,Nat.div_mul_cancel pd]
      simpa only [B,←Nat.card_eq_fintype_card] using ct.symm
    obtain ⟨P,hP⟩:=ih (d/p) smaller B deg
    let f: A→+(B⧸P):=(QuotientAddGroup.mk' P).comp π
    have onto:Function.Surjective f:=(QuotientAddGroup.mk'_surjective P).comp (QuotientAddGroup.mk'_surjective S)
    exact ⟨f.ker,(Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f onto).toEquiv).trans hP⟩

#print axioms prime_kernel
#print axioms quotient_of_size
end
end Green33SquareOrder
