import Green53FiniteConditionalCounts
import Green53FrameTrialTransfer

/-! # Surviving density averaged over independent ball centres -/

open scoped Pointwise

open Finset Green53BasisHoles Green53MedianQuotientThreshold Green53SyndromeRelationSampling
namespace Green51DensityRadiusBound
open scoped Classical

theorem maximal_slice {Ω Λ : Type*} [Fintype Ω] [Nonempty Ω] [Fintype Λ] [Nonempty Λ]
    (P : Ω→Λ→Prop) {q : ℝ} (lower : ∀ x,q≤ mass (fun a => P a x)) : ∃ a,q≤ mass (P a) := by
  classical
  obtain ⟨a,_,large⟩ := exists_max_image (univ : Finset Ω) (fun a => mass (P a)) univ_nonempty
  have small : q≤ mass (fun z : Λ×Ω => P z.2 z.1) := by
    rw [conditional_mass (fun x a => P a x),le_div_iff₀ (by exact_mod_cast Fintype.card_pos)]
    simpa [mul_comm] using sum_le_sum (s:=univ) (fun x _ => lower x)
  have swap := mass_equiv (Equiv.prodComm Λ Ω) (fun z : Ω×Λ => P z.1 z.2)
  exact ⟨a,small.trans (swap.le.trans (conditional_bound P fun z => large z (mem_univ _)))⟩

noncomputable def hamming_tail (n R : ℕ) := mass (fun x : Cube n => R<hammingNorm x)

theorem centre_mass {n : ℕ} (g : Frame n) (R : ℕ) (x : Cube n) :
    mass (fun c : Cube n => R<hammingDist (g x) (g c))=hamming_tail n R := by
  let e := g.toEquiv.trans (Equiv.addLeft (-(g x)))
  have same (c : Cube n) : (R<hammingDist (g x) (g c)) ↔ R<hammingNorm (e c) := by
    rw [hammingDist_eq_hammingNorm]; rfl
  exact (mass_ext same).trans (mass_equiv e (fun w => R<hammingNorm w))

theorem simultaneous_centres {K n : ℕ} (b : Fin K→Frame n) (R : ℕ) :
    ∃ c : Fin K→Cube n,(hamming_tail n R)^K ≤ mass (fun x : Cube n => ∀ i,R<hammingDist (b i x) (b i (c i))) := by
  apply maximal_slice
  intro x
  rw [coordinate_trials (fun i c => R<hammingDist (b i x) (b i c))]
  simp only [centre_mass,prod_const,card_univ,Fintype.card_fin,le_refl]

end Green51DensityRadiusBound

#print axioms Green51DensityRadiusBound.maximal_slice
#print axioms Green51DensityRadiusBound.hamming_tail
#print axioms Green51DensityRadiusBound.centre_mass
#print axioms Green51DensityRadiusBound.simultaneous_centres
