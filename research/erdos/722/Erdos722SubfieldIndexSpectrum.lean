import Erdos722EmbeddingAgreementFields
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Data.Nat.Totient

/-! In the full family of finite-field embeddings, count those with
each specified agreement field. The multiplicity is Euler's totient
of the relative index. -/
namespace Erdos722.EmbeddingAgreements
open Finset SublineInterpolation
open scoped Classical
variable {K L : Type*} [Field K] [Field L] [Fintype K] [Fintype L]

theorem agreement_index_cumulative (f : K →+* L) {h : ℕ} (dv : h∣fieldIndex (⊥ : Subfield K)) :
    ∑ j∈h.divisors,Nat.card {g : K →+* L // agreementIndex f g=j}=h := by
  have : Finite (K →+* L) := Finite.of_injective (fun g : K →+* L ↦ (g : K → L)) DFunLike.coe_injective
  let : Fintype (K →+* L) := Fintype.ofFinite _
  obtain ⟨U,_,hu⟩ := subfield_of_index (⊥ : Subfield K) dv
  have pos : h≠0 := (Nat.pos_of_dvd_of_pos dv Module.finrank_pos).ne'
  have test (g : K →+* L) : agreementIndex f g∈h.divisors ↔ matchesValues (U : Set K) f g := by
    rw [Nat.mem_divisors,and_iff_left pos,←hu]
    exact index_divides_iff_agree U f g
  have bins (i : ℕ) : Nat.card {g : K →+* L // agreementIndex f g=i} =
      (univ.filter fun g : K →+* L ↦ agreementIndex f g=i).card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp_rw [bins]
  rw [sum_card_fiberwise_eq_card_filter]
  have eq : (univ.filter fun g : K →+* L ↦ agreementIndex f g∈h.divisors)=
      univ.filter (fun g : K →+* L ↦ matchesValues (U : Set K) f g) := by ext g;simp only [mem_filter,mem_univ,true_and,test]
  rw [eq,←Fintype.card_subtype,←Nat.card_eq_fintype_card,valid_field_count,Subfield.closure_eq]
  exact hu

theorem agreement_index_count (f : K →+* L) {h : ℕ} (dv : h∣fieldIndex (⊥ : Subfield K)) :
    Nat.card {g : K →+* L // agreementIndex f g=h}=h.totient := by
  let S := {j : ℕ | j∣fieldIndex (⊥ : Subfield K)}
  have down : ∀ i j,i∣j → j∈S → i∈S := fun _ _ hd hj ↦ dvd_trans hd hj
  let c (i : ℕ) : ℤ := Nat.card {g : K →+* L // agreementIndex f g=i}
  have sumC : ∀ j>0,j∈S → ∑ i∈j.divisors,c i=(j:ℤ) := by
    intro j _ hj
    dsimp only [c]
    exact_mod_cast agreement_index_cumulative f hj
  have sumT : ∀ j>0,j∈S → ∑ i∈j.divisors,(i.totient:ℤ)=(j:ℤ) := by
    intro j _ _
    exact_mod_cast Nat.sum_totient j
  have pos : 0<h := Nat.pos_of_dvd_of_pos dv Module.finrank_pos
  have e := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on S down).mp sumC h pos dv
  have t := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on S down).mp sumT h pos dv
  exact_mod_cast (show (Nat.card {g : K →+* L // agreementIndex f g=h}:ℤ)=h.totient from e.symm.trans t)

theorem specified_agreement_field (f : K →+* L) (U : Subfield K) :
    Nat.card {g : K →+* L // f.eqLocusField g=U}=(fieldIndex U).totient := by
  have eq (g : K →+* L) : f.eqLocusField g=U ↔ agreementIndex f g=fieldIndex U := by
    constructor
    · exact congrArg fieldIndex
    · intro h
      exact le_antisymm ((subfield_index_iff _ _).mpr (h ▸ dvd_rfl)) ((subfield_index_iff _ _).mpr (h ▸ dvd_rfl))
  rw [Nat.card_congr (Equiv.subtypeEquivRight eq)]
  exact agreement_index_count f ((subfield_index_iff _ _).mp bot_le)

#print axioms agreement_index_cumulative
#print axioms agreement_index_count
#print axioms specified_agreement_field
end Erdos722.EmbeddingAgreements
