import Erdos722GeneratedCoordinateFields
import Mathlib.FieldTheory.Finite.Extension

/-! The cumulative distribution of the number of allowed images is
the finite-subfield divisor law, valid after arbitrary consistent anchors. -/
namespace Erdos722.SublineInterpolation
open Finset
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]

theorem degree_subfield (S : Subfield K) {h : ℕ} (dv : h∣Module.finrank S K) :
    ∃ T : Subfield K,S≤T ∧ Nat.card T=(Nat.card S)^h := by
  classical
  let : Fintype S := Fintype.ofFinite S
  let : NeZero h := ⟨(Nat.pos_of_dvd_of_pos dv Module.finrank_pos).ne'⟩
  obtain ⟨p,cp⟩ := CharP.exists S
  obtain ⟨_,hp,_⟩ := FiniteField.card S p
  let : Fact p.Prime := ⟨hp⟩
  let V := FiniteField.Extension S p h
  have dvd : Module.finrank S V∣Module.finrank S K := (FiniteField.finrank_extension S p h).symm ▸ dv
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd dvd
  refine ⟨f.toRingHom.fieldRange,?_,(Nat.card_congr f.toRingHom.rangeRestrictFieldEquiv.toEquiv).symm.trans
    (FiniteField.natCard_extension S p h)⟩
  intro z hz
  exact ⟨algebraMap S V ⟨z,hz⟩,f.commutes ⟨z,hz⟩⟩

theorem next_degree_cumulative (A : Set K) {h : ℕ} (dv : h∣Module.finrank (Subfield.closure A) K) :
    (univ.filter fun x : K ↦ nextDegree A x∣h).card=(Nat.card (Subfield.closure A))^h := by
  classical
  obtain ⟨T,le,size⟩ := degree_subfield (Subfield.closure A) dv
  let : Fintype T := Fintype.ofFinite T
  have eq : (univ.filter fun x : K ↦ nextDegree A x∣h)=univ.filter (fun x : K ↦ x∈T) := by
    ext x
    simp only [mem_filter,mem_univ,true_and,degree_divides_iff_mem A T le size x]
  rw [eq,←Fintype.card_subtype,←Nat.card_eq_fintype_card]
  exact size

omit [Fintype K] in
theorem next_degree_dvd (A : Set K) (x : K) :
    nextDegree A x∣Module.finrank (Subfield.closure A) K :=
  ⟨_,(degree_step A x).symm⟩

#print axioms degree_subfield
#print axioms next_degree_cumulative
#print axioms next_degree_dvd
end Erdos722.SublineInterpolation
