import HosoyaSubfieldSampling
import HosoyaProgressionSpectra

/-! A common sampling modulus for every offset in two fixed finite spectra. -/
namespace Arxiv.«2211.10788».HosoyaRecurrenceProducts
open Finset
noncomputable section
variable {K : Type*} [Field K]

theorem common_binomial_sampling (ι : K →+* ℂ) {u v : K} (up : u≠0) (vp : v≠0)
    (F G : FrequencyAlgebra ℂ) :
    ∃ D : ℕ, 0<D ∧ ∃ E : Finset ℂ, ∃ π : FrequencySpace →ₗ[ℚ]
        (FrequencySpace ⧸ Submodule.span ℚ {logClass (ι (u/v))}),
      (∀ z∈E, z≠0) ∧ Set.InjOn logClass (E : Set ℂ) ∧
      (∀ x∈E, ∀ y∈E, π (logClass x)=π (logClass y) → ∃ w : K, ι w=x/y) ∧
      (ι u)^D∈E ∧ (ι v)^D∈E ∧ π (logClass ((ι u)^D))=π (logClass ((ι v)^D)) ∧
      ∀ r : ℕ, 0<r →
        (sampleSpectrum r D F).coeff.support⊆E ∧ (sampleSpectrum r D G).coeff.support⊆E ∧
        ∀ a∈(sampleSpectrum r D F).coeff.support, ∀ b∈(sampleSpectrum r D G).coeff.support, a*b∈E := by
  classical
  let f := F.coeff.support.erase 0
  let g := G.coeff.support.erase 0
  let S : Finset ℂ := insert (ι u) (insert (ι v) (f ∪ g ∪ image₂ (·*·) f g))
  let P := Submodule.span ℚ {logClass (ι (u/v))}
  have fs : f⊆S := by intro a ha; simp [S,ha]
  have gs : g⊆S := by intro a ha; simp [S,ha]
  have fg {a b : ℂ} (ha : a∈f) (hb : b∈g) : a*b∈S := by
    have hab := mem_image₂_of_mem ha hb (f:=(·*·))
    simp [S,hab]
  have u0 := (map_ne_zero ι).mpr up
  have v0 := (map_ne_zero ι).mpr vp
  have nz (z : ℂ) (hz : z∈S) : z≠0 := by
    simp only [S,mem_insert,mem_union] at hz
    rcases hz with rfl|rfl|(ha|hb)|hab
    · exact u0
    · exact v0
    · exact (mem_erase.mp ha).1
    · exact (mem_erase.mp hb).1
    · obtain ⟨a,ha,b,hb,rfl⟩ := mem_image₂.mp hab
      exact mul_ne_zero (mem_erase.mp ha).1 (mem_erase.mp hb).1
  obtain ⟨D,dp,inj,ratios⟩ := subfield_sampling_step (ι:=ι) (u/v) (div_ne_zero up vp) S nz
  let E := S.image (fun z => z^D)
  have lift {x : ℂ} (hx : x∈S) : x^D∈E := mem_image_of_mem _ hx
  refine ⟨D,dp,E,P.mkQ,?_,inj,?_,lift (by simp [S]),lift (by simp [S]),?_,?_⟩
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hz
    exact pow_ne_zero _ (nz a ha)
  · intro x hx y hy eq
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact ratios a ha b hb ((Submodule.Quotient.eq P).mp eq)
  · apply (Submodule.Quotient.eq P).mpr
    rw [logClass_pow u0,logClass_pow v0,←smul_sub,←logClass_div u0 v0,←map_div₀]
    exact P.nsmul_mem (Submodule.subset_span (Set.mem_singleton _)) _
  · intro r rp
    have fa := sample_support F rp D
    have ga := sample_support G rp D
    refine ⟨fa.trans (image_subset_image fs),ga.trans (image_subset_image gs),?_⟩
    intro a ha b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (fa ha)
    obtain ⟨y,hy,rfl⟩ := mem_image.mp (ga hb)
    rw [←mul_pow]
    exact lift (fg hx hy)

#print axioms common_binomial_sampling
end
end Arxiv.«2211.10788».HosoyaRecurrenceProducts
