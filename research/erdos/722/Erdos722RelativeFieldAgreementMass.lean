import Erdos722ExactEqualizerAutomorphisms
import Erdos722FramedCircleData

/-! For a planted field embedding, exactly φ([K:S]) other field maps
have S as their entire equalizer, including the planted map when S=K. -/
namespace Erdos722.CircleAgreementSets
open Finset

variable {A K L : Type*} [Field A] [Field K] [Field L] [Finite K] [Finite L]

theorem relative_orbit [Algebra A K] [Algebra A L] (f : K →ₐ[A] L) :
    Function.Bijective (fun σ : K ≃ₐ[A] K ↦ f.comp σ.toAlgHom) := by
  have inj : Function.Injective (fun σ : K ≃ₐ[A] K ↦ f.comp σ.toAlgHom) := by
    intro σ τ eq
    ext x
    exact f.injective (AlgHom.congr_fun eq x)
  apply inj.bijective_of_nat_card_le
  have dv := FiniteField.nonempty_algHom_iff_finrank_dvd.mp (show Nonempty (K →ₐ[A] L) from ⟨f⟩)
  rw [FiniteField.natCard_algHom_of_finrank_dvd dv,IsGalois.card_aut_eq_finrank]

variable (S : Subfield K) (f : K →+* L)

omit [Finite K] [Finite L] in
theorem fixed_under_embedding (σ : K ≃ₐ[S] K) :
    (f.comp σ.toRingHom).eqLocusField f=S ↔ (∀ x : K,σ x=x ↔ ∃ a : S,algebraMap S K a=x) := by
  have mem (x : K) : x∈(f.comp σ.toRingHom).eqLocusField f ↔ σ x=x := f.injective.eq_iff
  have scalar (x : K) : x∈S ↔ ∃ a : S,algebraMap S K a=x :=
    ⟨fun h ↦ ⟨⟨x,h⟩,rfl⟩,fun ⟨a,e⟩ ↦ e ▸ a.property⟩
  constructor
  · intro eq x
    rw [←mem,eq,scalar]
  · intro each
    ext x
    exact (mem x).trans ((each x).trans (scalar x).symm)

noncomputable def exact_field_equiv :
    {σ : K ≃ₐ[S] K // ∀ x : K,σ x=x ↔ ∃ a : S,algebraMap S K a=x} ≃
      {g : K →+* L // g.eqLocusField f=S} := by
  let F : {σ : K ≃ₐ[S] K // ∀ x : K,σ x=x ↔ ∃ a : S,algebraMap S K a=x} → {g : K →+* L // g.eqLocusField f=S} :=
    fun σ ↦ ⟨f.comp σ.val.toRingHom,(fixed_under_embedding S f σ.val).mpr σ.property⟩
  apply Equiv.ofBijective F
  constructor
  · intro σ τ eq
    apply Subtype.ext
    ext x
    exact f.injective (RingHom.congr_fun (congrArg Subtype.val eq) x)
  · rintro ⟨g,eq⟩
    let := (f.comp S.subtype).toAlgebra
    let fa : K →ₐ[S] L := { f with commutes' := fun _ ↦ rfl }
    let ga : K →ₐ[S] L := { g with commutes' := fun a ↦ (show (a:K)∈g.eqLocusField f from eq.symm ▸ a.property) }
    obtain ⟨σ,h⟩ := (relative_orbit fa).2 ga
    have same : f.comp σ.toRingHom=g := RingHom.ext (fun x ↦ AlgHom.congr_fun h x)
    refine ⟨⟨σ,(fixed_under_embedding S f σ).mp (same ▸ eq)⟩,Subtype.ext same⟩

theorem equalizer_mass : Nat.card {g : K →+* L // g.eqLocusField f=S}=Nat.totient (Module.finrank S K) := by
  rw [←Nat.card_congr (exact_field_equiv S f),exact_base_automorphisms]

end Erdos722.CircleAgreementSets

#print axioms Erdos722.CircleAgreementSets.relative_orbit
#print axioms Erdos722.CircleAgreementSets.fixed_under_embedding
#print axioms Erdos722.CircleAgreementSets.exact_field_equiv
#print axioms Erdos722.CircleAgreementSets.equalizer_mass
