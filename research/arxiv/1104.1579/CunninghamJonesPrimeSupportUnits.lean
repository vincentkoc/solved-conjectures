import CunninghamJonesFibreFactorProduct
/-! Every factor value is a unit of the ring of integers with only 2 and 3 inverted. -/
namespace CunninghamChain.JonesUnitEquations
open Polynomial Algebra
open scoped Polynomial
noncomputable section
variable (K : Type*) [Field K] [CharZero K]

def localRing : Subalgebra ℤ K :=
  Algebra.adjoin ℤ ((integralClosure ℤ K : Set K) ∪ {(6:K)⁻¹})

omit [CharZero K] in
theorem integral_mem {x : K} (h : IsIntegral ℤ x) : x∈localRing K :=
  Algebra.subset_adjoin (Or.inl h)
omit [CharZero K] in
theorem inv_six_mem : (6:K)⁻¹∈localRing K := Algebra.subset_adjoin (Or.inr rfl)
theorem inv_two_mem : (2:K)⁻¹∈localRing K := by
  have eq : (2:K)⁻¹=3*6⁻¹:=by norm_num
  rw [eq]
  exact mul_mem (by simp) (inv_six_mem K)
theorem inv_three_mem : (3:K)⁻¹∈localRing K := by
  have eq : (3:K)⁻¹=2*6⁻¹:=by norm_num
  rw [eq]
  exact mul_mem (by simp) (inv_six_mem K)

variable {K}

theorem reciprocal_mem {j : ℕ} (hj : 0<j) {z : K} (root : aeval z (fibre j)=0) :
    2/z∈localRing K := by
  let p : ℤ[X] := C 2+C 3*jonesSumPolynomial 0 j
  have h:=zero_identity j (fibre_nonzero_root hj root)
  rw [root,mul_zero,eq_comm,mul_eq_zero] at h
  have pe : aeval (2/z) p=0 := by
    simp only [p,map_add,map_mul,aeval_C,map_ofNat] at ⊢
    exact h.resolve_left (pow_ne_zero _ (fibre_nonzero_root hj root))
  obtain ⟨dg,mo⟩:=jonesSumPolynomial_shape 0 j
  have pos : 0<(C 3*jonesSumPolynomial 0 j).degree :=
    natDegree_pos_iff_degree_pos.mp (by rw [natDegree_C_mul (by decide : (3:ℤ)≠0),dg];exact hj)
  have lc : p.leadingCoeff=3 := by
    rw [show p=C 2+C 3*jonesSumPolynomial 0 j by rfl,leadingCoeff_add_of_degree_lt (degree_C_le.trans_lt pos),
      leadingCoeff_mul,leadingCoeff_C,(mo hj).leadingCoeff,mul_one]
  have inte:=isIntegral_leadingCoeff_smul p (2/z) pe
  rw [lc] at inte
  have mem : (3:K)*(2/z)∈localRing K:=integral_mem K (by simpa using inte)
  have eq : 2/z=(3:K)⁻¹*(3*(2/z)):=by field_simp
  rw [eq];exact mul_mem (inv_three_mem K) mem

omit [CharZero K] in
theorem eval_mem {x : K} (h : x∈localRing K) (A : ℤ[X]) : aeval x A∈localRing K :=
  (Algebra.adjoin_le (by simpa using h : ({x}:Set K)⊆localRing K)) (aeval_mem_adjoin_singleton (p:=A) ℤ x)

def SupportedUnit (u : K) : Prop := u≠0 ∧ u∈localRing K ∧ u⁻¹∈localRing K

theorem factor_unit {j t : ℕ} (hj : 0<j) (odd : Odd t) {z : K} (root : aeval z (fibre j)=0)
    {A B : ℤ[X]} (fac : A*B=jonesSumPolynomial (jonesConstant t) j) :
    SupportedUnit (aeval (2/z) A) := by
  let a:=aeval (2/z) A
  let b:=aeval (2/z) B
  have h : 3*a*b=(2:K)^(t+1):=product_at_fibre hj odd root fac
  have n : a≠0 := by intro zero;rw [zero,mul_zero,zero_mul] at h;exact (pow_ne_zero _ (by norm_num : (2:K)≠0)) h.symm
  refine ⟨n,eval_mem (reciprocal_mem hj root) A,?_⟩
  change a⁻¹∈localRing K
  have e : a⁻¹=(3*b)*((2:K)⁻¹)^(t+1) := by
    have nb : b≠0 := by intro zero;rw [zero,mul_zero] at h;exact (pow_ne_zero _ (by norm_num : (2:K)≠0)) h.symm
    rw [inv_pow,←h];field_simp [n,nb]
  rw [e]
  exact mul_mem (mul_mem (by simp)
    (eval_mem (reciprocal_mem hj root) B)) (pow_mem (inv_two_mem K) _)

#print axioms factor_unit
end
end CunninghamChain.JonesUnitEquations
