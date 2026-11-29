import CunninghamJonesFactorDegreeCeiling

/-! Upper and lower bounds for powers of the constant term of a Jones factor. -/
namespace CunninghamChain.JonesSlope
open Polynomial
open scoped Polynomial

private theorem root_upper {m j : ℕ} (hm : 2 ≤ m) {z : ℂ}
    (hz : ((jonesSumPolynomial m j).map (Int.castRingHom ℂ)).IsRoot z) :
    ‖z‖^j ≤ 2*(m:ℝ) := by
  let f := Int.castRingHom ℂ
  have e := congrArg (fun p : ℂ[X] => p.eval z) (jones_geometric_map f m j)
  change ((jonesSumPolynomial m j).map f).eval z=0 at hz
  have eq : 0=z^(j+1)+((m:ℂ)-1)*z-m := by
    simpa only [eval_mul,eval_sub,eval_pow,eval_X,eval_one,eval_C,eval_add,hz,mul_zero,f,
      Int.coe_castRingHom,Int.cast_natCast] using e
  have he : z^(j+1)=(m:ℂ)-((m:ℂ)-1)*z := by linear_combination -eq
  have sep := (jones_root_distance hm hz).1
  have size : (2:ℝ)≤ m := by exact_mod_cast hm
  have nm : ‖(m:ℂ)-1‖=(m:ℝ)-1 := by
    rw [←Complex.ofReal_natCast,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  have up := norm_sub_le (m:ℂ) (((m:ℂ)-1)*z)
  rw [←he,norm_pow,norm_mul,nm,Complex.norm_natCast,pow_succ] at up
  apply le_of_mul_le_mul_right (a:=‖z‖) _ (by linarith)
  nlinarith [mul_nonneg (show (0:ℝ)≤ m by positivity) (sub_nonneg.mpr sep.le)]

private theorem upper_prod {m j : ℕ} (s : Multiset ℂ)
    (h : ∀ z∈s, ‖z‖^j≤2*(m:ℝ)) : ‖s.prod‖^j ≤ (2*(m:ℝ))^s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    have v := h z (Multiset.mem_cons_self ..)
    have w := ih (fun a ha => h a (Multiset.mem_cons_of_mem ha))
    simpa only [Multiset.card_cons,Multiset.prod_cons,norm_mul,mul_pow,pow_succ,
      mul_comm,mul_left_comm,mul_assoc] using mul_le_mul v w (by positivity) (by positivity)

/-- The two powers use consecutive exponents. Both estimates hold for every monic
integral divisor and every positive degree, without factoring the Jones constant. -/
theorem constant_bounds {t j : ℕ} (ht : 3≤t) (ho : Odd t)
    {A : ℤ[X]} (ha : A.Monic) (dv : A∣jonesSumPolynomial (jonesConstant t) j) :
    2^((t-2)*A.natDegree) ≤ (A.coeff 0).natAbs^(j+1) ∧
      (A.coeff 0).natAbs^j ≤ 2^((t+1)*A.natDegree) := by
  let m := jonesConstant t
  have d3 : 3∣2^t+1 := by simpa using ho.nat_add_dvd_pow_add_pow 2 1
  have mp : 3*m=2*(2^t+1) := by dsimp [m,jonesConstant];have := Nat.div_mul_cancel d3;omega
  have pw : 2^t=2^(t-2)*4 := by
    conv_lhs => rw [show t=t-2+2 by omega,pow_add]
    rfl
  have hpow := Nat.two_pow_pos (t-2)
  have lo : 2*2^(t-2) ≤ m-1 := by omega
  have hm : 2≤ m := by omega
  have ev : A.eval 1 ≠0 := by
    intro h
    obtain ⟨B,hB⟩ := dv
    have eq := congrArg (fun p : ℤ[X] => p.eval 1) hB
    simp [jonesSumPolynomial,eval_finsetSum,h] at eq
    have : 0<(jonesConstant t:ℤ) := by exact_mod_cast (by omega : 0< m)
    omega
  have bnd := jones_factor_at_one_bound hm ha dv
  have l := (Nat.pow_le_pow_left lo A.natDegree).trans
    ((Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr ev)).trans bnd)
  rw [mul_pow,←pow_mul] at l
  refine ⟨Nat.le_of_mul_le_mul_left l (by positivity),?_⟩
  let f := Int.castRingHom ℂ
  let G := A.map f
  have hc : G.roots.card=A.natDegree :=
    (IsAlgClosed.splits G).natDegree_eq_card_roots.symm.trans (ha.natDegree_map _)
  have h := upper_prod G.roots fun z hz => root_upper hm
    ((isRoot_of_mem_roots hz).dvd (Polynomial.map_dvd f dv))
  have co := congrArg norm ((IsAlgClosed.splits G).coeff_zero_eq_prod_roots_of_monic (ha.map f))
  simp at co
  rw [hc,←co,show G.coeff 0=f (A.coeff 0) from coeff_map ..] at h
  have upper : (A.coeff 0).natAbs^j ≤ (2*m)^A.natDegree := by
    exact_mod_cast (by simpa [f,Complex.norm_intCast] using h :
      ((A.coeff 0).natAbs:ℝ)^j ≤ (2*(m:ℝ))^A.natDegree)
  rw [pow_mul]
  apply upper.trans (Nat.pow_le_pow_left _ _)
  rw [pow_succ]
  omega

#print axioms constant_bounds
end CunninghamChain.JonesSlope
