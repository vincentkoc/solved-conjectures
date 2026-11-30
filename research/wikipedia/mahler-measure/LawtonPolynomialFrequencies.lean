import LawtonFiniteBands
import Mathlib.Analysis.Complex.Basic

/-! The frequencies in the squared modulus are differences of exponents in the support. -/

open MeasureTheory Finset Complex MvPolynomial
open scoped ComplexConjugate

namespace MultivariableMahlerMeasure.Quantitative

variable {n : ℕ}

def SupportWidth (P : MvPolynomial (Fin n) ℂ) (D : ℕ) : Prop :=
  ∀ u ∈ P.support, ∀ v ∈ P.support, ∀ j, |(u j:ℤ)-(v j:ℤ)| ≤ (D:ℤ)

theorem totalDegree_width (P : MvPolynomial (Fin n) ℂ) : SupportWidth P P.totalDegree := by
  intro u hu v hv j
  have h₁ := (monomial_le_degreeOf j hu).trans (degreeOf_le_totalDegree P j)
  have h₂ := (monomial_le_degreeOf j hv).trans (degreeOf_le_totalDegree P j)
  exact abs_le.mpr ⟨by omega,by omega⟩

private theorem monomial_wave (u : Fin n →₀ ℕ) (θ : Fin n → ℝ) (z : ℂ) :
    eval (torusPoint θ) (monomial u z) = z*wave (fun j => (u j:ℤ)) θ := by
  rw [eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
  congr 1
  apply Finset.prod_congr rfl
  intro j _
  unfold torusPoint tone
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem eval_expansion (P : MvPolynomial (Fin n) ℂ) (θ : Fin n → ℝ) :
    eval (torusPoint θ) P = ∑ u ∈ P.support, coeff u P * wave (fun j => (u j:ℤ)) θ := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  simp_rw [monomial_wave]

theorem Band.sum {ι : Type*} {D : ℕ} (S : Finset ι) (f : ι → (Fin n → ℝ) → ℂ)
    (hf : ∀ i ∈ S, Band D (f i)) : Band D (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [sum_empty]; exact Band.const (n := n) D 0
  | insert i S hi ih =>
    rw [sum_insert hi]
    exact (hf i (mem_insert_self _ _)).add (ih fun j hj => hf j (mem_insert_of_mem hj))

theorem norm_sq_band (P : MvPolynomial (Fin n) ℂ) {D : ℕ} (hD : SupportWidth P D) :
    Band D (fun θ => ((‖eval (torusPoint θ) P‖^2:ℝ):ℂ)) := by
  classical
  let e (u : Fin n →₀ ℕ) : Fin n → ℤ := fun j => (u j:ℤ)
  let F (u v : Fin n →₀ ℕ) : (Fin n → ℝ) → ℂ :=
    (coeff u P * conj (coeff v P)) • wave (e u + -e v)
  have hf (u) (hu : u ∈ P.support) (v) (hv : v ∈ P.support) : Band D (F u v) :=
    .scale _ (.freq _ (hD u hu v hv))
  have hh := Band.sum P.support _ (fun u hu => Band.sum P.support _ (hf u hu))
  convert hh using 1
  funext θ
  change ((‖eval (torusPoint θ) P‖^2:ℝ):ℂ) = (∑ u ∈ P.support, ∑ v ∈ P.support, F u v) θ
  rw [ofReal_pow,← Complex.mul_conj',eval_expansion,map_sum,Finset.sum_mul]
  simp only [Finset.sum_apply,F,Pi.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [map_mul,wave_add,Pi.mul_apply,← wave_conj]
  dsimp [e]
  ring

#print axioms MultivariableMahlerMeasure.Quantitative.totalDegree_width
#print axioms MultivariableMahlerMeasure.Quantitative.norm_sq_band

end MultivariableMahlerMeasure.Quantitative
