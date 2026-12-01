import Mathlib.GroupTheory.QuotientGroup.Basic

/-! A side character of a finite Galois group determines one coset of
simultaneous sign characters, multiplicatively in the side class. -/
namespace Erdos478.ParityResolved
open Function QuotientGroup
noncomputable section
variable {G B A : Type*} [Group G] [Group B] [CommGroup A]

def sideQuotient (χ : G →* B) (onto : Surjective χ) (f : G →* A) :
    B →* A ⧸ χ.ker.map f :=
  let W := χ.ker.map f
  let φ := (QuotientGroup.mk' W).comp f
  let ψ := QuotientGroup.lift χ.ker φ (fun g hg ↦
    (QuotientGroup.eq_one_iff (f g)).mpr (show f g∈W from ⟨g,hg,rfl⟩))
  ψ.comp (QuotientGroup.quotientKerEquivOfSurjective χ onto).symm.toMonoidHom

theorem sideQuotient_apply (χ : G →* B) (onto : Surjective χ) (f : G →* A) (g : G) :
    sideQuotient χ onto f (χ g)=(f g : A ⧸ χ.ker.map f) := by
  let e := QuotientGroup.quotientKerEquivOfSurjective χ onto
  have hg : χ g=e (g : G ⧸ χ.ker) := rfl
  change QuotientGroup.lift χ.ker ((QuotientGroup.mk' (χ.ker.map f)).comp f)
    (fun x hx ↦ (QuotientGroup.eq_one_iff _).mpr (show f x∈χ.ker.map f from ⟨x,hx,rfl⟩)) (e.symm (χ g))=(f g : A ⧸ χ.ker.map f)
  rw [hg,e.symm_apply_apply]
  rfl

theorem sideQuotient_onto (χ : G →* B) (hχ : Surjective χ) (f : G →* A) (hf : Surjective f) :
    Surjective (sideQuotient χ hχ f) := by
  intro q
  obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨g,rfl⟩ := hf a
  exact ⟨χ g,sideQuotient_apply χ hχ f g⟩

#print axioms sideQuotient
#print axioms sideQuotient_apply
#print axioms sideQuotient_onto
end
end Erdos478.ParityResolved
