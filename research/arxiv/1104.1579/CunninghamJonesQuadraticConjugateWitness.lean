import CunninghamJonesIntegralQuadraticHorner
import CunninghamJonesFactorOrders

/-! A degree-two divisor supplies conjugate complex roots and integer trace and norm. -/
namespace CunninghamChain.JonesQuadraticTrace
open Polynomial Finset
open scoped Polynomial

theorem ones_value {R : Type*} [CommRing R] (z : R) (n : ℕ) :
    value z (List.replicate n 1) = ∑ i ∈ range n,z^i := by
  induction n with
  | zero => simp [value]
  | succ n ih =>
    rw [List.replicate_succ,value,ih,geom_sum_succ]
    simp [add_comm]

theorem real_positive_sum (m : ℕ) (hm : 2 ≤ m) (x : ℝ) (hx : 0 ≤ x) :
    0 < (m:ℝ)+x*value x (List.replicate 26 1) := by
  rw [ones_value]
  positivity

theorem root_data {m : ℕ} (hm : 2 ≤ m) {A : ℤ[X]} (mon : A.Monic)
    (deg : A.natDegree=2) (dv : A ∣ jonesSumPolynomial m 26) :
    ∃ (s b : ℤ) (z : ℂ), z^2=(s:ℂ)*z-b ∧ z.im≠0 ∧
      (s:ℝ)=2*z.re ∧ (b:ℝ)=‖z‖^2 ∧ 1 ≤ ‖z‖ ∧
      (m:ℂ)+z*value z (List.replicate 26 1)=0 ∧
      z^27=(m:ℂ)-((m:ℂ)-1)*z := by
  let f := Int.castRingHom ℂ
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_root (A.map f)
    (show (A.map f).degree≠0 by
      rw [degree_eq_natDegree (mon.map _).ne_zero,mon.natDegree_map,deg]; decide)
  have hA := A.as_sum_range_C_mul_X_pow
  rw [deg] at hA
  have top : A.coeff 2=1 := deg ▸ mon.coeff_natDegree
  have shape : A=C (A.coeff 0)+C (A.coeff 1)*X+X^2 := by
    simpa [Finset.sum_range_succ,top] using hA
  have zz : z^2=(-(A.coeff 1):ℂ)*z-(A.coeff 0:ℂ) := by
    change (A.map f).eval z=0 at hz
    rw [shape] at hz
    simp [f] at hz
    linear_combination hz
  have hp := hz.dvd (Polynomial.map_dvd f dv)
  have v : (m:ℂ)+z*value z (List.replicate 26 1)=0 := by
    change ((jonesSumPolynomial m 26).map f).eval z=0 at hp
    rw [ones_value,Finset.mul_sum]
    simpa only [f,jonesSumPolynomial,Polynomial.map_add,map_C,Polynomial.map_sum,
      Polynomial.map_pow,Polynomial.map_mul,map_X,eval_mul,eval_add,eval_C,eval_finsetSum,eval_pow,eval_X,
      Int.coe_castRingHom,Int.cast_natCast,pow_succ'] using hp
  have id := congrArg (Polynomial.eval z) (jones_geometric_map f m 26)
  change ((jonesSumPolynomial m 26).map f).eval z=0 at hp
  simp only [eval_mul,eval_sub,eval_one,eval_add,eval_C,eval_pow,eval_X,hp,mul_zero] at id
  have aff : z^27=(m:ℂ)-((m:ℂ)-1)*z := by
    change 0=z^27+((m:ℂ)-1)*z-m at id
    linear_combination -id
  have ni : z.im≠0 := by
    intro zero
    have eq : z=(z.re:ℂ) := by apply Complex.ext <;> simp [zero]
    by_cases pos : 0 ≤ z.re
    · have h := v
      rw [ones_value,eq] at h
      have via : ((m:ℝ)+z.re*∑ i∈range 26,z.re^i : ℝ)=0 := by exact_mod_cast h
      exact (real_positive_sum m hm _ pos).ne' (by rwa [ones_value])
    · have h := congrArg Complex.re aff
      nth_rewrite 1 [eq] at h
      simp [zero,←Complex.ofReal_pow] at h
      have hneg : z.re^27 < 0 := (by decide : Odd 27).pow_neg (lt_of_not_ge pos)
      have mm : (2:ℝ) ≤ m := by exact_mod_cast hm
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ (m:ℝ)-1 by linarith) (le_of_lt (lt_of_not_ge pos))]
  have hi := congrArg Complex.im zz
  have hr := congrArg Complex.re zz
  simp [pow_two,Complex.mul_im,Complex.mul_re] at hi hr
  have tr : ((-A.coeff 1:ℤ):ℝ)=2*z.re := by
    push_cast
    apply (mul_right_cancel₀ ni)
    linarith
  have norm : ((A.coeff 0:ℤ):ℝ)=‖z‖^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    push_cast at tr
    nlinarith only [hr,congrArg (· * z.re) tr]
  have bp : 0 < A.coeff 0 := by
    have nz : z≠0 := fun h=>ni (by rw [h]; rfl)
    have : 0 < ‖z‖^2 := pow_pos (norm_pos_iff.mpr nz) 2
    exact_mod_cast (norm.trans_gt this)
  have r1 : 1 ≤ ‖z‖ := by
    have ge : (1:ℝ) ≤ (A.coeff 0:ℝ) := by exact_mod_cast (show 1 ≤ A.coeff 0 by omega)
    nlinarith [norm_nonneg z]
  exact ⟨-A.coeff 1,A.coeff 0,z,by simpa using zz,ni,tr,norm,r1,v,aff⟩

#print axioms root_data
end CunninghamChain.JonesQuadraticTrace
