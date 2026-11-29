import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! # Finite Gram matrices for simultaneous parity readings -/

open scoped Pointwise

namespace Green53CorrelatedReadings
open Finset Matrix
variable {I R : Type*} [Fintype I]

noncomputable def gram_entry (A:Finset R) (w:I → R → ℝ) : Matrix I I ℝ :=
  fun i j => ∑ r∈A,w i r*w j r

theorem gram_symmetric (A:Finset R) (w:I → R → ℝ) : (gram_entry A w).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply,star_trivial,gram_entry]
  apply sum_congr rfl
  intro r _
  ring

theorem gram_quadratic (A:Finset R) (w:I → R → ℝ) (t:I → ℝ) :
    t ⬝ᵥ (gram_entry A w *ᵥ t) = ∑ r∈A,(∑ i,t i*w i r)^2 := by
  classical
  let f := fun i j r => (t i*w i r)*(t j*w j r)
  have first : t ⬝ᵥ (gram_entry A w *ᵥ t)=∑ i,∑ j,∑ r∈A,f i j r := by
    simp only [dotProduct,Matrix.mulVec,gram_entry,sum_mul,mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro r _
    dsimp [f]
    ring
  rw [first]
  have swap (i:I) : ∑ j,∑ r∈A,f i j r = ∑ r∈A,∑ j,f i j r := sum_comm
  simp_rw [swap]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  simp only [f,pow_two,sum_mul,mul_sum]
  exact sum_comm

theorem gram_positive (A:Finset R) (w:I → R → ℝ) : (gram_entry A w).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨gram_symmetric A w,?_⟩
  intro x
  simpa only [star_trivial,gram_quadratic] using (sum_nonneg (s:=A) (fun r _ => sq_nonneg (∑ i,x i*w i r)))

theorem gram_bound (A:Finset R) (w:I → R → ℝ) (c:ℝ)
    (bound : ∀ i,∀ r∈A,|w i r|≤c) (i j:I) :
    |gram_entry A w i j|≤(A.card:ℝ)*c^2 := by
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _r∈A,c^2 := by
      apply sum_le_sum
      intro r hr
      rw [abs_mul,pow_two]
      exact mul_le_mul (bound i r hr) (bound j r hr) (abs_nonneg _) ((abs_nonneg _).trans (bound i r hr))
    _ = _ := by simp [nsmul_eq_mul]
end Green53CorrelatedReadings

#print axioms Green53CorrelatedReadings.gram_entry
#print axioms Green53CorrelatedReadings.gram_symmetric
#print axioms Green53CorrelatedReadings.gram_quadratic
#print axioms Green53CorrelatedReadings.gram_positive
#print axioms Green53CorrelatedReadings.gram_bound
