import Green51AdaptiveEditBudget
import Green51SliceSumsetDensity

/-! # Transferring the observed edit law to the limiting Poisson coefficient -/

open scoped Pointwise

open Finset Real Green53BasisHoles Green51UniformSliceSpectrum Green51SlicePoissonHistogram
namespace Green51RootedSumsetInfluence
open scoped Classical Pointwise

noncomputable def physical_failures (n s H : ℕ) (lam ε : ℝ) :=
  (slice n s).filter fun A => ∃ C : Finset (Cube n), edit_distance A C≤H ∧
    ε*edit_distance A C*s < edit_deviation A C (exp (-lam))

theorem change_center {n : ℕ} (A C : Finset (Cube n)) (u v : ℝ) :
    edit_deviation A C v ≤ edit_deviation A C u+(edit_distance A C:ℝ)*A.card*|u-v| := by
  let x : ℝ := (C+C).card-((A+A).card:ℝ)
  let d : ℝ := (C.card:ℝ)-A.card
  change |x-d*A.card*v|≤|x-d*A.card*u|+_
  have b := abs_add_le (x-d*A.card*u) (d*A.card*(u-v))
  rw [show x-d*A.card*u+d*A.card*(u-v)=x-d*A.card*v by ring,abs_mul,abs_mul,
    abs_of_nonneg (by positivity : 0≤(A.card:ℝ))] at b
  apply b.trans (add_le_add (le_refl _) ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (card_gap A C) (by positivity : 0≤(A.card:ℝ))) (abs_nonneg _)

theorem missing_error {n : ℕ} (A : Finset (Cube n)) (lam : ℝ) :
    |missing_density A-exp (-lam)| = |((A+A).card:ℝ)/(2:ℝ)^n-(1-exp (-lam))| := by
  rw [missing_density,card_compl,Nat.cast_sub (card_le_univ _)]
  have order : Fintype.card (Cube n)=2^n := by simp [Cube,Fintype.card_pi]
  rw [order,Nat.cast_pow,Nat.cast_ofNat,sub_div,div_self (by positivity : (2:ℝ)^n≠0)]
  rw [←abs_neg];congr 1;ring

theorem physical_subset {n s H : ℕ} (sp : 0< s) {lam ε : ℝ} (ep : 0<ε)
    (bound : 3/(n:ℝ)+2*(8*(n:ℝ)+1)*H/s ≤ ε/2) :
    physical_failures n s H lam ε ⊆ reliable_failures n s ∪ sumset_failures n s lam (ε/2) := by
  classical
  intro A hA
  obtain ⟨mem,C,limit,bad⟩ := mem_filter.mp hA
  by_contra outside
  have ok : A∉reliable_failures n s := fun h => outside (mem_union_left _ h)
  have sharp : |missing_density A-exp (-lam)| ≤ ε/2 := by
    rw [missing_error]
    by_contra! hi
    exact outside (mem_union_right _ (mem_filter.mpr ⟨mem,hi.le⟩))
  have sz := (mem_powersetCard.mp mem).2
  let h := edit_distance A C
  have hr : (h:ℝ) ≤ H := by exact_mod_cast limit
  have base := observed_edit_error A C sz ok
  have delta := change_center A C (missing_density A) (exp (-lam))
  rw [sz] at delta
  have cost := base
  change edit_deviation A C (missing_density A) ≤ (h:ℝ)*(3*s/n)+2*(8*n+1:ℝ)*(h:ℝ)^2 at cost
  change edit_deviation A C (exp (-lam)) ≤ edit_deviation A C (missing_density A)+(h:ℝ)*s*_ at delta
  have tail := mul_le_mul_of_nonneg_left sharp (show 0≤(h:ℝ)*s by positivity)
  have factor : (h:ℝ)*(3*s/n)+2*(8*n+1:ℝ)*(h:ℝ)^2 ≤ (h:ℝ)*s*(ε/2) := by
    have first := mul_le_mul_of_nonneg_left bound (show 0≤(h:ℝ)*s by positivity)
    have ha := mul_le_mul_of_nonneg_left hr (show 0≤2*(8*(n:ℝ)+1)*h by positivity)
    have ne : (s:ℝ)≠0 := by exact_mod_cast sp.ne'
    calc _ ≤ (h:ℝ)*(3*s/n)+2*(8*n+1:ℝ)*h*H := by nlinarith only [ha]
         _ = (h:ℝ)*s*(3/n+2*(8*n+1:ℝ)*H/s) := by field_simp [ne] <;> ring
         _ ≤ _ := first
  change ε*(h:ℝ)*s < edit_deviation A C (exp (-lam)) at bad
  nlinarith only [bad,delta,cost,tail,factor]

end Green51RootedSumsetInfluence

#print axioms Green51RootedSumsetInfluence.physical_failures
#print axioms Green51RootedSumsetInfluence.change_center
#print axioms Green51RootedSumsetInfluence.missing_error
#print axioms Green51RootedSumsetInfluence.physical_subset
