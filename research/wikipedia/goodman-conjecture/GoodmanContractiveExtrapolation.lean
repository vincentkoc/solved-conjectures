import FormalConjectures.Wikipedia.GoodmanConjecture

/-! Extrapolation by successive contractive first-order recurrences. -/
namespace GoodmanConjecture.RationalCoefficients

theorem original_type : (type_of% @GoodmanConjecture.goodman_conjecture) ↔
    ∀ (f : ℂ → ℂ) (p n : ℕ), IsPValent f p → IsNormalized f → p < n →
      ‖coeff f n‖ ≤ goodmanBound f p n := Iff.rfl

/-- The sequence is annihilated by a product of first-order shift operators with
characteristic roots in the closed unit disk. Roots may repeat. -/
def Contractive : ℕ → (ℕ → ℂ) → Prop
  | 0, a => ∀ n, a n=0
  | p+1, a => ∃ u : ℂ, ‖u‖ ≤ 1 ∧ Contractive p (fun n => a (n+1)-u*a n)

/-- Vanishing of the indicated forward difference on the nonnegative integers. -/
def Vanishing : ℕ → (ℕ → ℝ) → Prop
  | 0, P => ∀ n, P n=0
  | p+1, P => Vanishing p (fun n => P (n+1)-P n)

private theorem contraction_step {u : ℂ} (hu : ‖u‖ ≤ 1) (a b : ℂ) :
    ‖b-u*a‖ ≤ ‖a‖+‖b‖ := by
  have h := norm_sub_le b (u*a)
  rw [norm_mul] at h
  nlinarith [mul_le_mul_of_nonneg_right hu (norm_nonneg a)]

/-- Alternating initial bounds extrapolate past the final interpolation node. -/
theorem alternating_extrapolation (p : ℕ) (a : ℕ → ℂ) (P : ℕ → ℝ)
    (roots : Contractive p a) (poly : Vanishing p P)
    (initial : ∀ j < p, ‖a j‖ ≤ (-1 : ℝ)^(p-1-j)*P j)
    (n : ℕ) (hn : p ≤ n+1) : ‖a n‖ ≤ P n := by
  induction p generalizing a P n with
  | zero =>
    rw [show a n=0 from roots n,show P n=0 from poly n,norm_zero]
  | succ p ih =>
    obtain ⟨u,hu,smaller⟩ := roots
    have diff (j : ℕ) (hj : j < p) :
        ‖a (j+1)-u*a j‖ ≤ (-1 : ℝ)^(p-1-j)*(P (j+1)-P j) := by
      have l := initial j (by omega)
      have r := initial (j+1) (by omega)
      rw [show p+1-1-j=(p-1-j)+1 by omega,pow_succ] at l
      rw [show p+1-1-(j+1)=p-1-j by omega] at r
      linarith [contraction_step hu (a j) (a (j+1))]
    have start : ‖a p‖ ≤ P p := by simpa using initial p (by omega)
    have hn' : p ≤ n := by omega
    clear hn
    induction n, hn' using Nat.le_induction with
    | base => exact start
    | succ n h prev =>
      have d := ih _ _ smaller poly diff n (by omega)
      change ‖a (n+1)-u*a n‖ ≤ P (n+1)-P n at d
      have us : ‖u*a n‖ ≤ ‖a n‖ := by
        rw [norm_mul]
        exact (mul_le_mul_of_nonneg_right hu (norm_nonneg _)).trans_eq (one_mul _)
      have tri := norm_add_le (a (n+1)-u*a n) (u*a n)
      rw [sub_add_cancel] at tri
      linarith

#print axioms GoodmanConjecture.RationalCoefficients.original_type
#print axioms GoodmanConjecture.RationalCoefficients.alternating_extrapolation
end GoodmanConjecture.RationalCoefficients
