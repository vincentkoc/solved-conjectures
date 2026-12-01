import Erdos722CompletePuncturedCircleSpectrum
import Erdos722PrimeDivisorAgreementLaw

/-! A computable complete row of the distance distribution, expressed
only in the prime, field orders, and ordered-triple multiplicity. -/
namespace Erdos722.CircleAgreementSets
open Finset OnePoint CircleInterpolation SublinePencils SublineEmbeddings
open scoped Classical

def degreeWeight (p D j : ℕ) :=
  let e := Nat.log p (j-1)
  if 0<e ∧ e∣D ∧ j=p^e+1 then ((p^D+1).choose 3/(p^e+1).choose 3)*Nat.totient (D/e) else 0

def agreementTable (p D N m j : ℕ) :=
  completeHistogram (p^D+1) (fun k ↦ (p^D+1).choose k*shortMultiplicity N m k) (degreeWeight p D) j

variable {K L : Type*} [Field K] [Field L] [DecidableEq K] [DecidableEq L] [Fintype K] [Fintype L]
variable (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F]

theorem high_degree_weight (ep : E≠⊤) (ec : 2<Fintype.card E) (u : OnePoint K ↪ OnePoint L)
    (hu : u∈fullMaps E F) (p : ℕ) [hp : Fact p.Prime] [CharP K p] {D j : ℕ} (sk : Fintype.card K=p^D) (high : 3≤j) :
    ((fullMaps E F).filter (fun v ↦ (locus v u).card=j)).card=degreeWeight p D j := by
  classical
  by_cases h : ∃ e : ℕ,0<e ∧ e∣D ∧ j=p^e+1
  · obtain ⟨e,pe,dv,rfl⟩ := h
    simpa only [degreeWeight,Nat.add_sub_cancel,Nat.log_pow hp.out.one_lt,pe,dv,true_and,if_true] using
      prime_power_agreement_count E F ep ec u hu p sk pe dv
  · have zero := (high_support_iff E F ep ec u hu p sk high).not.mpr h
    have test : ¬(0<Nat.log p (j-1) ∧ Nat.log p (j-1)∣D ∧ j=p^(Nat.log p (j-1))+1) := fun t ↦ h ⟨_,t⟩
    simp only [degreeWeight,if_neg test,Nat.eq_zero_of_not_pos zero]

theorem full_agreement_table (ep : E≠⊤) (ec : 2<Fintype.card E) (u : OnePoint K ↪ OnePoint L)
    (hu : u∈fullMaps E F) (p : ℕ) [Fact p.Prime] [CharP K p] {D : ℕ} (sk : Fintype.card K=p^D) (j : ℕ) :
    ((fullMaps E F).filter (fun v ↦ (locus v u).card=j)).card=
      agreementTable p D (Fintype.card (OnePoint L)) (if Nat.card E=Nat.card F then Nat.card (K →+* L) else 0) j := by
  classical
  have size : (univ : Finset (OnePoint K)).card=p^D+1 := by
    rw [card_univ,show Fintype.card (OnePoint K)=Fintype.card K+1 from Fintype.card_option,sk]
  apply complete_from_moments (fullMaps E F) (fun v ↦ (locus v u).card)
  · exact fun v _ ↦ size ▸ card_le_card (subset_univ (locus v u))
  · intro k hk
    simpa only [univ_inter,size] using punctured_moment E F ep ec u univ (k:=k) (by omega)
  · exact fun i ↦ high_degree_weight E F ep ec u hu p sk (by omega)

end Erdos722.CircleAgreementSets

#print axioms Erdos722.CircleAgreementSets.degreeWeight
#print axioms Erdos722.CircleAgreementSets.agreementTable
#print axioms Erdos722.CircleAgreementSets.high_degree_weight
#print axioms Erdos722.CircleAgreementSets.full_agreement_table
