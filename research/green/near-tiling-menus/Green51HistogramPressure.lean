import Green51TranslatePartitionBound

/-! # Exponential tests for the entire fixed-size representation histogram -/

open scoped Pointwise

open Finset Real
namespace Green51NearTilingMenus
open scoped Classical Pointwise
variable {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]

noncomputable def score (B A : Finset G) (φ : ℕ → ℝ) : ℝ :=
  (∑ x:G,φ (representation B A x))/(A.card:ℝ)

theorem exponential_product (B A : Finset G) (φ : ℕ → ℝ) :
    (∏ x:G,(exp (φ (representation B A x)))^((A.card:ℝ)⁻¹))=exp (score B A φ) := by
  simp_rw [←exp_mul]
  rw [←exp_sum,score,div_eq_mul_inv,sum_mul]

theorem score_bound (A : Finset G) (ap : A.Nonempty) {b : ℕ} (order : Fintype.card G=b*A.card)
    {z : ℝ} (zp : 0<z) (φ : ℕ → ℝ) :
    (∑ B∈(univ : Finset G).powerset,z^B.card*exp (score B A φ))≤
      (polynomial z A.card (fun j => exp (φ j)))^b := by
  simpa only [partition,exponential_product] using partition_bound A ap order zp (fun j => exp (φ j)) (fun _ => (exp_pos _).le)

theorem level_count (A : Finset G) (ap : A.Nonempty) {b : ℕ} (order : Fintype.card G=b*A.card)
    {z : ℝ} (zp : 0<z) (φ : ℕ → ℝ) {γ : ℝ} (C : Finset (Finset G))
    (level : ∀ B∈C,B.card=b ∧ γ≤ score B A φ) :
    (C.card:ℝ)*z^b*exp γ≤(polynomial z A.card (fun j => exp (φ j)))^b := by
  apply le_trans _ (score_bound A ap order zp φ)
  calc
    _ = ∑ _B∈C,z^b*exp γ := by simp;ring
    _ ≤ ∑ B∈C,z^B.card*exp (score B A φ) := by
      apply sum_le_sum
      intro B mem
      obtain ⟨sz,ge⟩ := level B mem
      rw [sz]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr ge) (by positivity)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun B _ => mem_powerset.mpr (subset_univ B)) (fun _ _ _ => by positivity)

end Green51NearTilingMenus

#print axioms Green51NearTilingMenus.score
#print axioms Green51NearTilingMenus.exponential_product
#print axioms Green51NearTilingMenus.score_bound
#print axioms Green51NearTilingMenus.level_count
