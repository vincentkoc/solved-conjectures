import Erdos478ObservableCrossEntropy
import Erdos478FrequencyBinCapacity

/-! # Uniform sampling and monotonicity of the total information in a sample -/
namespace Erdos478.WeightedInformation
open Finset Real SampleEntropy
noncomputable section
variable {X Y : Type*} [DecidableEq Y]

def uniform (I : Finset X) (hI : I.Nonempty) : Law X where
  support := I
  weight := fun _ => (I.card:ℝ)⁻¹
  positive := fun _ _ => inv_pos.mpr (by exact_mod_cast card_pos.mpr hI)
  total := by simp [nsmul_eq_mul,card_ne_zero.mpr hI]

theorem uniform_mean (I : Finset X) (hI : I.Nonempty) (g : X → ℝ) :
    (uniform I hI).mean g=(∑ x∈I,g x)/I.card := by
  simp only [Law.mean,uniform,←mul_sum,div_eq_inv_mul]

theorem uniform_mass (I : Finset X) (hI : I.Nonempty) (f : X → Y) (y : Y) :
    (uniform I hI).mass f y=(freq I f y:ℝ)/I.card := by
  simp [Law.mass,uniform,freq,nsmul_eq_mul,div_eq_mul_inv]

theorem uniform_info (I : Finset X) (hI : I.Nonempty) (f : X → Y) (x : X) :
    (uniform I hI).info f x=information I f x := by
  rw [Law.info,uniform_mass,←log_inv,inv_div,information]

theorem uniform_source (I : Finset X) (hI : I.Nonempty) :
    (uniform I hI).sourceEntropy=log I.card := by
  change (uniform I hI).mean (fun _ => -log ((I.card:ℝ)⁻¹))=_
  rw [Law.mean_const,log_inv,neg_neg]

def totalInfo (I : Finset X) (f : X → Y) := ∑ x∈I,information I f x

theorem totalInfo_nonneg (I : Finset X) (f : X → Y) : 0≤totalInfo I f :=
  sum_nonneg fun _ hx => information_nonneg hx

theorem uniform_entropy (I : Finset X) (hI : I.Nonempty) (f : X → Y) :
    (uniform I hI).entropy f=totalInfo I f/I.card := by simp only [Law.entropy,uniform_mean,uniform_info,totalInfo]

theorem totalInfo_mono {S I : Finset X} (sub : S⊆I) (f : X → Y) :
    totalInfo S f≤totalInfo I f := by
  by_cases hs : S.Nonempty
  · have hi := hs.mono sub
    let Q := uniform I hi
    have isub : S.image f⊆I.image f := image_subset_image sub
    have pos (y : Y) (hy : y∈I.image f) : 0<Q.mass f y := (Q.imageLaw f).positive y hy
    have sm : ∑ y∈S.image f,Q.mass f y≤1 := by
      rw [←Q.mass_total f]
      exact sum_le_sum_of_subset_of_nonneg isub (fun y hy _ => (pos y hy).le)
    have e := (uniform S hs).observable_cross_entropy f (Q.mass f) (fun y hy => pos y (isub hy)) sm
    rw [uniform_entropy,uniform_mean] at e
    change totalInfo S f/(S.card:ℝ) ≤ (∑ x∈S,Q.info f x)/S.card at e
    simp only [Q,uniform_info] at e
    exact ((div_le_div_iff_of_pos_right (by exact_mod_cast card_pos.mpr hs)).mp e).trans
      (sum_le_sum_of_subset_of_nonneg sub (fun _ hx _ => information_nonneg hx))
  · rw [not_nonempty_iff_eq_empty.mp hs]
    simpa [totalInfo] using totalInfo_nonneg I f

#print axioms totalInfo_mono
end
end Erdos478.WeightedInformation
