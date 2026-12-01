import Erdos722ScalarAgreementSpectrum
import Erdos722QuadraticPlaneScalarOrders

/-! Over p^D, a high agreement size is exactly p^e+1 for a
positive divisor e of D. Its multiplicity is a closed integer formula. -/
namespace Erdos722.CircleAgreementSets
open Finset OnePoint Matrix CircleInterpolation SublinePencils TwoPunctures QuadraticCircleRigidity
open scoped Classical
variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L]

omit [DecidableEq K] in
theorem relative_exponents (p : ℕ) [hp : Fact p.Prime] [CharP K p] {D : ℕ} (sk : Fintype.card K=p^D)
    (S : Subfield K) : ∃ e : ℕ,0<e ∧ D=e*Module.finrank S K ∧ Nat.card S=p^e := by
  let := ZMod.algebra S p
  let e := Module.finrank (ZMod p) S
  have size : Nat.card S=p^e := (FiniteField.pow_finrank_eq_natCard p S).symm
  have card := Module.natCard_eq_pow_finrank (K:=S) (V:=K)
  rw [size,←pow_mul,Nat.card_eq_fintype_card,sk] at card
  exact ⟨e,Module.finrank_pos,Nat.pow_right_injective hp.out.two_le card,size⟩

variable (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F]

theorem prime_power_agreement_count (ep : E≠⊤) (ec : 2<Fintype.card E) (u : OnePoint K ↪ OnePoint L)
    (hu : u∈fullMaps E F) (p : ℕ) [hp : Fact p.Prime] [CharP K p] {D e : ℕ} (sk : Fintype.card K=p^D)
    (pe : 0<e) (dv : e∣D) :
    ((fullMaps E F).filter (fun v ↦ (locus v u).card=p^e+1)).card=
      ((p^D+1).choose 3/(p^e+1).choose 3)*Nat.totient (D/e) := by
  obtain ⟨S,sz⟩ := scalar_at_degree p pe dv sk
  let : Fintype S := Fintype.ofFinite _
  obtain ⟨d,_,eq,sd⟩ := relative_exponents p sk S
  have ss := Nat.pow_right_injective hp.out.two_le (sd.symm.trans sz)
  subst d
  have rank : D/e=Module.finrank S K := by rw [eq,Nat.mul_div_cancel_left _ pe]
  have count := scalar_agreement_formula E F ep ec u hu S
  rwa [sz,Nat.card_eq_fintype_card,sk,←rank] at count

theorem high_support_iff (ep : E≠⊤) (ec : 2<Fintype.card E) (u : OnePoint K ↪ OnePoint L)
    (hu : u∈fullMaps E F) (p : ℕ) [Fact p.Prime] [CharP K p] {D j : ℕ} (sk : Fintype.card K=p^D) (high : 3≤j) :
    0<((fullMaps E F).filter (fun v ↦ (locus v u).card=j)).card ↔
      ∃ e : ℕ,0<e ∧ e∣D ∧ j=p^e+1 := by
  classical
  constructor
  · intro pos
    obtain ⟨v,hv⟩ := card_pos.mp pos
    obtain ⟨hv,size⟩ := mem_filter.mp hv
    obtain ⟨S,a,rep⟩ := three_agreements E F ep ec hv hu (size ▸ high)
    let : Fintype S := Fintype.ofFinite _
    obtain ⟨e,pe,eq,sz⟩ := relative_exponents p sk S
    refine ⟨e,pe,⟨_,eq⟩,?_⟩
    rw [←size,subfield_support_eq S a rep,embedded_size,sz]
  · rintro ⟨e,pe,dv,rfl⟩
    obtain ⟨S,sz⟩ := scalar_at_degree p pe dv sk
    let : Fintype S := Fintype.ofFinite _
    rw [←sz,scalar_spectrum E F ep ec u hu S]
    apply Nat.mul_pos
    · apply card_pos.mpr
      refine ⟨Sublines.subline S.subtype (Equiv.refl _) 1,?_⟩
      simp only [design,Sublines.blocks,mem_filter,mem_univ,true_and]
      exact ⟨1,rfl⟩
    · exact Nat.totient_pos.mpr Module.finrank_pos

end Erdos722.CircleAgreementSets

#print axioms Erdos722.CircleAgreementSets.relative_exponents
#print axioms Erdos722.CircleAgreementSets.prime_power_agreement_count
#print axioms Erdos722.CircleAgreementSets.high_support_iff
