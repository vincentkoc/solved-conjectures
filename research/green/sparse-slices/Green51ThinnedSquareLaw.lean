import Green51BinomialSliceMixture
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic.ComputeDegree

/-! # Exact Bernoulli mixture of fixed-size missing-direction ratios -/

open scoped Pointwise

namespace Green51SliceThreshold
open Green51DirectionProfiles Polynomial Finset
open scoped Polynomial

theorem mass_share {r j : ℕ} (hj : j≤2*r) (p : ℝ) :
    mass (2*r) j p * share r j = ((squareP^r).coeff j:ℝ)*(p/2)^j*(1-p)^(2*r-j) := by
  have pos : (0:ℝ)<((2*r).choose j:ℝ) := by exact_mod_cast Nat.choose_pos hj
  unfold mass share base
  push_cast
  rw [div_pow]
  field_simp <;> ring

theorem weight_rescale {m j : ℕ} (hj : j≤m) {p : ℝ} (hp : p<1) :
    (1-p)^m * (p/(2*(1-p)))^j = (p/2)^j * (1-p)^(m-j) := by
  have h := sub_pos.mpr hp
  have split : (1-p)^m = (1-p)^(m-j)*(1-p)^j := by rw [←pow_add,Nat.sub_add_cancel hj]
  rw [split,mul_assoc,←mul_pow]
  have eq : (1-p)*(p/(2*(1-p)))=p/2 := by field_simp
  rw [eq,mul_comm]

theorem weighted_square {p : ℝ} (hp : p<1) (r : ℕ) :
    ∑ j∈range (2*r+1), mass (2*r) j p * share r j = (1-p^2/2)^r := by
  let z := p/(2*(1-p))
  let P := (squareP^r).map (Nat.castRingHom ℝ)
  have degree : P.natDegree < 2*r+1 := by
    have sd : squareP.natDegree=2 := by unfold squareP; compute_degree!
    have bound := Polynomial.natDegree_map_le (f:=Nat.castRingHom ℝ) (p:=squareP^r)
    rw [natDegree_pow,sd] at bound
    dsimp [P]
    omega
  calc
    _ = ∑ j∈range (2*r+1), (1-p)^(2*r)*(P.coeff j*z^j) := by
      apply sum_congr rfl
      intro j hj
      have bound : j≤2*r := by simpa using hj
      rw [mass_share bound]
      dsimp [P,z]
      rw [coeff_map]
      change _ = (1-p)^(2*r)*(((squareP^r).coeff j:ℝ)*(p/(2*(1-p)))^j)
      rw [mul_left_comm,weight_rescale bound hp]
      ring
    _ = (1-p)^(2*r)*P.eval z := by rw [←mul_sum,eval_eq_sum_range' degree]
    _ = _ := by
      dsimp [P]
      rw [Polynomial.map_pow,eval_pow,pow_mul,←mul_pow]
      congr 1
      have h := sub_ne_zero.mpr hp.ne'
      norm_num [squareP,z] <;> field_simp <;> ring

end Green51SliceThreshold

#print axioms Green51SliceThreshold.mass_share
#print axioms Green51SliceThreshold.weight_rescale
#print axioms Green51SliceThreshold.weighted_square
