import HosoyaFrequencyAlgebra

/-! Recover the frequency product from its values and eliminate a polynomial singleton amplitude. -/
namespace Arxiv.«2211.10788».HosoyaRecurrenceProducts
open Polynomial Finset
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

theorem frequency_product_of_moments (F G : FrequencyAlgebra K) {u v A B : K}
    (hu : u≠0) (hv : v≠0) (nf : ∀ a ∈ F.coeff.support, a≠0)
    (ng : ∀ b ∈ G.coeff.support, b≠0)
    (h : ∀ n : ℕ, momentHom n F * momentHom n G = A*u^n+B*v^n) :
    F*G=MonoidAlgebra.single u (C A)+MonoidAlgebra.single v (C B) := by
  classical
  apply MonoidAlgebra.coeffEquiv.injective
  apply Finsupp.ext
  intro x
  change (F*G).coeff x = (MonoidAlgebra.single u (C A) + MonoidAlgebra.single v (C B)).coeff x
  by_cases hx : x=0
  · subst x
    have zero : (F*G).coeff 0=0 := by
      rw [MonoidAlgebra.coeff_mul,Finsupp.sum]
      apply Finset.sum_eq_zero
      intro a ha
      apply Finset.sum_eq_zero
      intro b hb
      simp [mul_ne_zero (nf a ha) (ng b hb)]
    simp [zero,hu,hv]
  · apply frequency_coefficients _ hx
    intro n
    rw [map_mul,h,map_add]
    simp [momentHom]

private def augmentation : FrequencyAlgebra K →+* K[X] :=
  MonoidAlgebra.liftNCRingHom (RingHom.id _) (1 : K →* K[X]) (fun _ _ => Commute.all ..)

theorem geometric_of_singleton_spectrum (F G : FrequencyAlgebra K) {u v A B : K}
    (nonzero : A+B≠0)
    (prod : F*G = MonoidAlgebra.single u (C A) + MonoidAlgebra.single v (C B))
    (single : (F.coeff.support : Set K).Subsingleton) :
    ∃ a ∈ F.coeff.support, ∀ n : ℕ, momentHom n F=momentHom 0 F*a^n := by
  classical
  have aug := congrArg (augmentation (K:=K)) prod
  rw [map_mul,map_add] at aug
  have eval_single (a c : K) :
      augmentation (MonoidAlgebra.single a (C c))=C c := by simp [augmentation]
  rw [eval_single,eval_single,←map_add] at aug
  have unit : IsUnit (augmentation F) :=
    isUnit_of_mul_isUnit_left (aug ▸ (isUnit_iff_ne_zero.mpr nonzero).map C)
  have fne : F≠0 := fun h => by simp [h] at unit
  have nonempty : F.coeff.support.Nonempty := by
    apply Finsupp.support_nonempty_iff.mpr
    intro z
    apply fne
    ext x; simp [z]
  obtain ⟨a,ha⟩ := nonempty
  have one : F=MonoidAlgebra.single a (F.coeff a) := by
    ext x
    by_cases eq : a=x
    · simp [eq]
    · have h : x ∉ F.coeff.support := fun hx => eq (single ha hx)
      simp [Finsupp.notMem_support_iff.mp h,eq]
  rw [one] at unit
  have pu : IsUnit (F.coeff a) := by simpa [augmentation] using unit
  obtain ⟨c,_,hc⟩ := Polynomial.isUnit_iff.mp pu
  refine ⟨a,ha,?_⟩
  intro n
  rw [one,←hc]
  simp [momentHom]

#print axioms frequency_product_of_moments
#print axioms geometric_of_singleton_spectrum
end
end Arxiv.«2211.10788».HosoyaRecurrenceProducts
