import Green51OccupancyTypeScores

/-! # Likelihood ratios for exact representation histograms -/

open scoped Pointwise

open Finset Real Green51NearTilingMenus
namespace Green51OccupancyTypes
open scoped Classical Pointwise
variable {G : Type*} [AddGroup G] [Fintype G] [DecidableEq G]

def binomial_atom (a j : ℕ) (p q : ℝ) : ℝ := a.choose j*(p^j*q^(a-j))
noncomputable def likelihood (a : ℕ) (p q : ℝ) (μ : ℕ → ℝ) (j : ℕ) := μ j/binomial_atom a j p q
noncomputable def divergence (a : ℕ) (p q : ℝ) (μ : ℕ → ℝ) :=
  ∑ j∈range (a+1),μ j*log (likelihood a p q μ j)

theorem atom_positive {p q : ℝ} (pp : 0<p) (qp : 0<q) {a j : ℕ} (le : j≤a) : 0<binomial_atom a j p q := by
  have hp : (0:ℝ)<a.choose j := by exact_mod_cast Nat.choose_pos le
  unfold binomial_atom
  positivity

theorem likelihood_mean {a : ℕ} {p q : ℝ} (pp : 0<p) (qp : 0<q) (μ : ℕ → ℝ) (total : ∑ j∈range (a+1),μ j=1) :
    binomial_transform p q a (likelihood a p q μ)=1 := by
  rw [←total]
  unfold binomial_transform
  apply sum_congr rfl
  intro j hj
  have pos := atom_positive pp qp (Nat.le_of_lt_succ (mem_range.mp hj))
  change _*(p^j*q^(a-j)*(μ j/binomial_atom a j p q))=_
  rw [←mul_assoc]
  change (binomial_atom a j p q)*(μ j/binomial_atom a j p q)=μ j
  field_simp

theorem sample_likelihood {A B : Finset G} {b : ℕ} (ap : A.Nonempty) (order : Fintype.card G=b*A.card)
    {p q : ℝ} (pp : 0<p) (qp : 0<q) {μ : ℕ → ℝ} (mem : B∈typed_samples A b μ) :
    (∏ x:G,(likelihood A.card p q μ (representation B A x))^((A.card:ℝ)⁻¹))=
      exp (b*divergence A.card p q μ) := by
  let φ := fun j => log (likelihood A.card p q μ j)
  have pos (x:G) : 0<likelihood A.card p q μ (representation B A x) :=
    div_pos (positive_on_sample mem x) (atom_positive pp qp (row_le B A x))
  calc
    _ = ∏ x:G,(exp (φ (representation B A x)))^((A.card:ℝ)⁻¹) := by
      apply prod_congr rfl;intro x hx;rw [show exp (φ (representation B A x))=_ from exp_log (pos x)]
    _ = exp (score B A φ) := exponential_product B A φ
    _ = _ := by rw [score_of_type ap order mem];rfl

end Green51OccupancyTypes

#print axioms Green51OccupancyTypes.binomial_atom
#print axioms Green51OccupancyTypes.likelihood
#print axioms Green51OccupancyTypes.divergence
#print axioms Green51OccupancyTypes.atom_positive
#print axioms Green51OccupancyTypes.likelihood_mean
#print axioms Green51OccupancyTypes.sample_likelihood
