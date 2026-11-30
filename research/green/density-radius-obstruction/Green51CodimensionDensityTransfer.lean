import Green51MeanHammingCentres
import Green53SublinearRadiusLaw
import FormalConjectures.GreensOpenProblems.«51»

/-! # Transfer of a Hamming obstruction to Green's unrestricted density function -/

open scoped Pointwise

open Finset Green53BasisHoles Green53ExactMedianCaps Green53MedianAffineBlocking Green53MedianQuotientThreshold
  Green53SyndromeRelationSampling Green53ThreeZeroHammingWindow
namespace Green51DensityRadiusBound
open scoped Classical

theorem good_frame {K n : ℕ} {P : (Fin K→Frame n)→Prop} (rare : fail_share K n P<1) :
    ∃ b,P b := by
  by_contra! no
  have eqn : mass (fun b => ¬P b)=1 :=
    (mass_ext (fun b => iff_true_intro (no b))).trans unrestricted_mass
  rw [failure_mass,eqn] at rare
  exact (lt_irrefl _ rare)

theorem density_transfer {K n R : ℕ} (b : Fin K→Frame n) (α : ℝ)
    (enough : α≤(hamming_tail n R)^K) :
    ∃ c : Fin K→Cube n,Green51.guaranteedMaxCosetDim n α≤radius_dimension b c R (∅ : Finset (Cube n)) := by
  classical
  obtain ⟨c,many⟩ := simultaneous_centres b R
  let A := univ.filter fun x : Cube n => ∀ i,R<hammingDist (b i x) (b i (c i))
  have density : α≤(A.dens:ℝ) := by
    apply (enough.trans many).trans_eq
    rw [nnratCast_dens]; exact mass_finset _ A (by intro x; simp [A])
  have eqn : (↑(A+A) : Set (Cube n))=erased_uncovered b c R ∅+erased_uncovered b c R ∅ := by
    rw [coe_add]; congr 1 <;> ext x <;> simp [A,erased_uncovered,Green53PairedComplements.uncovered]
  refine ⟨c,?_⟩
  unfold radius_dimension
  rw [←eqn]
  exact Nat.sInf_le ⟨A,density,rfl⟩

end Green51DensityRadiusBound

#print axioms Green51DensityRadiusBound.good_frame
#print axioms Green51DensityRadiusBound.density_transfer
