import Erdos722CoordinateDegreeDistribution
import Erdos722AnchorExtensionFibers

/-! For a fixed embedding of a finite field, agreement of a second
embedding on a subfield is a divisibility test on its equalizer index. -/
namespace Erdos722.EmbeddingAgreements
open SublineInterpolation
variable {K L : Type*} [Field K] [Field L] [Fintype K]

noncomputable def fieldIndex (S : Subfield K) := Module.finrank S K

theorem field_order (U : Subfield K) : Nat.card K=(Nat.card U)^(fieldIndex U) :=
  Module.natCard_eq_pow_finrank

theorem subfield_index_iff (U V : Subfield K) : U≤V ↔ fieldIndex V∣fieldIndex U := by
  constructor
  · intro le
    let : Algebra U V := (Subfield.inclusion le).toAlgebra
    have : IsScalarTower U V K := IsScalarTower.of_algebraMap_eq' rfl
    exact ⟨_,(Module.finrank_mul_finrank U V K).symm.trans (Nat.mul_comm _ _)⟩
  · rintro ⟨j,h⟩
    apply (subfield_le_size_iff U V).mpr
    refine ⟨j,Nat.pow_left_injective (n:=fieldIndex V) Module.finrank_pos.ne' ?_⟩
    change (Nat.card V)^(fieldIndex V)=((Nat.card U)^j)^(fieldIndex V)
    rw [←field_order V,field_order U,
      ←pow_mul,Nat.mul_comm j]
    exact congrArg ((Nat.card U)^·) h

theorem subfield_of_index (U : Subfield K) {h : ℕ} (dv : h∣fieldIndex U) :
    ∃ V : Subfield K,U≤V ∧ fieldIndex V=h := by
  obtain ⟨j,hj⟩ := dv
  have jdv : j∣Module.finrank U K := ⟨h,hj.trans (Nat.mul_comm _ _)⟩
  obtain ⟨V,le,card⟩ := degree_subfield U jdv
  have pos : 0<j := Nat.pos_of_dvd_of_pos jdv Module.finrank_pos
  refine ⟨V,le,Nat.mul_left_cancel pos ?_⟩
  apply Nat.pow_right_injective (show 1<Nat.card U from Finite.one_lt_card)
  dsimp only
  rw [pow_mul,←card,←field_order V,field_order U]
  exact congrArg ((Nat.card U)^·) (hj.trans (Nat.mul_comm _ _))

noncomputable def agreementIndex (f g : K →+* L) := fieldIndex (f.eqLocusField g)

theorem index_divides_iff_agree (U : Subfield K) (f g : K →+* L) :
    agreementIndex f g∣fieldIndex U ↔ ∀ x∈U,g x=f x := by
  rw [agreementIndex,←subfield_index_iff]
  exact ⟨fun le x hx ↦ (le hx).symm,fun he x hx ↦ (he x hx).symm⟩

#print axioms fieldIndex
#print axioms field_order
#print axioms subfield_index_iff
#print axioms subfield_of_index
#print axioms agreementIndex
#print axioms index_divides_iff_agree
end Erdos722.EmbeddingAgreements
