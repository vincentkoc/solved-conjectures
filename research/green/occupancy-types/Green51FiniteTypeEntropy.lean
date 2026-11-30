import Green51BinomialTypeLikelihood

/-! # Finite relative entropy bounds on fixed-size samples -/

open scoped Pointwise

open Finset Real Green51NearTilingMenus Green39WeightedSubsetAverage
namespace Green51OccupancyTypes
open scoped Classical Pointwise
variable {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]

noncomputable def type_fraction (A : Finset G) (b : ℕ) (μ : ℕ → ℝ) :=
  ((typed_samples A b μ).card:ℝ)/((Fintype.card G).choose b:ℝ)

theorem type_count (A : Finset G) (ap : A.Nonempty) {b : ℕ} (order : Fintype.card G=b*A.card)
    {p q : ℝ} (pp : 0<p) (qp : 0<q) (norm : p+q=1) (μ : ℕ → ℝ) (nn : ∀ j,0≤μ j)
    (total : ∑ j∈range (A.card+1),μ j=1) :
    ((typed_samples A b μ).card:ℝ)*(p^b*q^(Fintype.card G-b))*exp (b*divergence A.card p q μ)≤1 := by
  let f := likelihood A.card p q μ
  have nonneg (j : ℕ) : 0≤f j := by dsimp [f,likelihood,binomial_atom];exact div_nonneg (nn j) (by positivity)
  have upper := weighted_transform A ap order pp qp norm f nonneg
  rw [show binomial_transform p q A.card f=1 from likelihood_mean pp qp μ total,one_pow] at upper
  apply le_trans _ upper
  unfold avg
  calc
    _ = ∑ _B∈typed_samples A b μ,p^b*q^(Fintype.card G-b)*exp (b*divergence A.card p q μ) := by simp;ring
    _ = ∑ B∈typed_samples A b μ,p^B.card*q^(Fintype.card G-B.card)*(∏ x:G,(f (representation B A x))^((A.card:ℝ)⁻¹)) := by
      apply sum_congr rfl
      intro B mem
      rw [(mem_typed.mp mem).1,sample_likelihood ap order pp qp mem]
    _ ≤ _ := by
      simp only [card_univ]
      apply sum_le_sum_of_subset_of_nonneg (fun B _ => mem_powerset.mpr (subset_univ B))
      intro B _ _
      exact mul_nonneg (by positivity) (prod_nonneg (fun x _ => rpow_nonneg (nonneg _) _))

theorem entropy_bound (A : Finset G) (ap : A.Nonempty) {b : ℕ} (order : Fintype.card G=b*A.card)
    {p q : ℝ} (pp : 0<p) (qp : 0<q) (norm : p+q=1) (μ : ℕ → ℝ) (nn : ∀ j,0≤μ j)
    (total : ∑ j∈range (A.card+1),μ j=1) :
    type_fraction A b μ*binomial_atom (Fintype.card G) b p q≤exp (-(b:ℝ)*divergence A.card p q μ) := by
  have fit : b≤Fintype.card G := order ▸ Nat.le_mul_of_pos_right b (card_pos.mpr ap)
  have pos : (0:ℝ)<(Fintype.card G).choose b := by exact_mod_cast Nat.choose_pos fit
  unfold type_fraction binomial_atom
  have cancel : ((typed_samples A b μ).card:ℝ)/((Fintype.card G).choose b:ℝ)*
      (((Fintype.card G).choose b:ℝ)*(p^b*q^(Fintype.card G-b)))=((typed_samples A b μ).card:ℝ)*(p^b*q^(Fintype.card G-b)) := by field_simp
  have h := type_count A ap order pp qp norm μ nn total
  rw [cancel,neg_mul,exp_neg,←one_div]
  exact (le_div_iff₀ (exp_pos _)).mpr h

end Green51OccupancyTypes

#print axioms Green51OccupancyTypes.type_fraction
#print axioms Green51OccupancyTypes.type_count
#print axioms Green51OccupancyTypes.entropy_bound
