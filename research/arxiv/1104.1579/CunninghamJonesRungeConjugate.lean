import CunninghamJonesQuadraticConjugateWitness

/-! A quadratic divisor of an even geometric sum supplies a nonreal quadratic root. -/
open Polynomial Finset
open CunninghamChain.JonesQuadraticTrace
namespace CunninghamChain.JonesRunge

theorem even_root_data (q : ℕ) {m : ℕ} (hm : 2 ≤ m) {A : ℤ[X]} (mon : A.Monic)
    (deg : A.natDegree=2) (dv : A ∣ jonesSumPolynomial m (2*q)) :
    ∃ (s b : ℤ) (z : ℂ), z^2=(s:ℂ)*z-b ∧ z.im≠0 ∧
      (s:ℝ)=2*z.re ∧ (b:ℝ)=‖z‖^2 ∧ 1 ≤ ‖z‖ ∧
      (m:ℂ)+z*value z (List.replicate (2*q) 1)=0 ∧
      z^(2*q+1)=(m:ℂ)-((m:ℂ)-1)*z := by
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
  have v : (m:ℂ)+z*value z (List.replicate (2*q) 1)=0 := by
    change ((jonesSumPolynomial m (2*q)).map f).eval z=0 at hp
    rw [ones_value,Finset.mul_sum]
    simpa only [f,jonesSumPolynomial,Polynomial.map_add,map_C,Polynomial.map_sum,
      Polynomial.map_pow,Polynomial.map_mul,map_X,eval_mul,eval_add,eval_C,eval_finsetSum,eval_pow,eval_X,
      Int.coe_castRingHom,Int.cast_natCast,pow_succ'] using hp
  have id := congrArg (Polynomial.eval z) (jones_geometric_map f m (2*q))
  change ((jonesSumPolynomial m (2*q)).map f).eval z=0 at hp
  simp only [eval_mul,eval_sub,eval_one,eval_add,eval_C,eval_pow,eval_X,hp,mul_zero] at id
  have aff : z^(2*q+1)=(m:ℂ)-((m:ℂ)-1)*z := by
    change 0=z^(2*q+1)+((m:ℂ)-1)*z-m at id
    linear_combination -id
  have ni : z.im≠0 := by
    intro zero
    have eq : z=(z.re:ℂ) := by apply Complex.ext <;> simp [zero]
    by_cases pos : 0 ≤ z.re
    · have h := v
      rw [ones_value,eq] at h
      have via : ((m:ℝ)+z.re*∑ i∈range (2*q),z.re^i : ℝ)=0 := by exact_mod_cast h
      exact (show 0 < (m:ℝ)+z.re*∑ i∈range (2*q),z.re^i by positivity).ne' via
    · have h := congrArg Complex.re aff
      nth_rewrite 1 [eq] at h
      simp [zero,←Complex.ofReal_pow] at h
      have hneg : z.re^(2*q+1) < 0 := (show Odd (2*q+1) from ⟨q,rfl⟩).pow_neg (lt_of_not_ge pos)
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

#print axioms even_root_data
end CunninghamChain.JonesRunge
