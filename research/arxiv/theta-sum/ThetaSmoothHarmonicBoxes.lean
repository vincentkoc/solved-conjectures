import ThetaPrimeTensorEnergy
import ThetaSparseSquareApproximation

/-! Geometric polynomials on prime powers are exactly harmonic polynomials on smooth finite boxes. -/
namespace Arxiv.«2501.03234».ThetaSmoothHarmonicBoxes
open Finset Filter DirichletCharacter ThetaPrimeTensorEnergy ThetaSparseSquareApproximation
noncomputable section

def box (s : Finset ℕ) (B : ℕ) : Finset ℕ :=
  univ.image (label (k:=B) (fun j : s => j.val))

theorem positive {s : Finset ℕ} {B : ℕ} (hs : ∀ j∈s,j.Prime) : 0∉box s B := by
  intro hz
  obtain ⟨a,_,he⟩ := mem_image.mp hz
  exact (prod_pos (fun j _ => pow_pos (hs j.val j.property).pos ((a j).val)) :
    0<label (fun j : s => j.val) a).ne' he

theorem covers {s : Finset ℕ} (M : ℕ) (hs : ∀ n∈Ico 1 M,n.primeFactors ⊆ s) :
    ∀ᶠ B : ℕ in atTop,Ico 1 M ⊆ box s B := by
  filter_upwards [eventually_gt_atTop (∑ n∈Ico 1 M,∑ j∈s,n.factorization j)] with B hB
  intro n hn
  have nz : n≠0 := by have := (mem_Ico.mp hn).1;omega
  have h (j : s) : n.factorization j.val<B :=
    lt_of_le_of_lt ((single_le_sum (f:=n.factorization) (fun _ _ => Nat.zero_le _) j.property).trans
      (single_le_sum (f:=fun m : ℕ => ∑ i∈s,m.factorization i) (fun _ _ => Nat.zero_le _) hn)) hB
  let a (j : s) : Fin B := ⟨_,h j⟩
  refine mem_image.mpr ⟨a,mem_univ _,?_⟩
  change (∏ j : s,j.val ^ n.factorization j.val)=n
  rw [←Finset.prod_subtype s (fun _ => Iff.rfl) (fun j => j ^ n.factorization j)]
  rw [←prod_subset (hs n hn) (fun j _ hj => by
    rw [(Finsupp.notMem_support_iff.mp (show j∉n.factorization.support from hj)),pow_zero])]
  exact (Nat.prod_primeFactors_pow_factorization nz).symm

variable {p : ℕ} [Fact p.Prime]

theorem geometric (χ : DirichletCharacter ℂ p) {s : Finset ℕ} (hs : ∀ j∈s,j.Prime) (B : ℕ) :
    poly (box s B) χ = ∏ j : s,∑ a : Fin B,(χ (j.val:ZMod p)/(j.val:ℂ))^a.val := by
  classical
  rw [poly,box,sum_image (fun _ _ _ _ h => unique_labels _ (fun j : s => hs j j.property) Subtype.val_injective h),
    Fintype.prod_sum]
  apply sum_congr rfl;intro a _
  simp [label,Nat.cast_prod,Finset.prod_div_distrib,div_pow]

#print axioms covers
#print axioms geometric
end
end Arxiv.«2501.03234».ThetaSmoothHarmonicBoxes
