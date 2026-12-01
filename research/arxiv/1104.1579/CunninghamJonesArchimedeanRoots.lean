import CunninghamJonesPaperUnitReduction

/-! The fixed interpolation nodes lie in the closed unit disk, whereas all
roots of an exceptional specialization escape it at an explicit rate. -/
namespace CunninghamChain.JonesUnitEquations
open Finset Polynomial
open scoped Polynomial

theorem at_complex (m j : ℕ) (z : ℂ) :
    aeval z (jonesSumPolynomial m j)=(m:ℂ)+∑ i∈range j,z^(i+1) := by
  simp [jonesSumPolynomial]

theorem node_identity {j : ℕ} (hj : 0 < j) (i : Node j) (σ : Tower j →+* ℂ) :
    3*(σ (point i))^(j+1)=σ (point i)+2 := by
  let x:=σ (point i)
  have root:=node_eq_int i
  have nz:=fibre_nonzero_root hj root
  have z:=zero_identity j nz
  have zz := z.symm.trans ((congrArg ((2:Tower j)*·) root).trans (mul_zero _))
  have e:=congrArg σ ((mul_eq_zero.mp zz).resolve_left (pow_ne_zero _ nz))
  change σ (2+3*aeval (point i) (jonesSumPolynomial 0 j))=σ 0 at e
  have sp (y : Tower j) : σ (aeval y (jonesSumPolynomial 0 j))=
      aeval (σ y) (jonesSumPolynomial 0 j) := by simp [jonesSumPolynomial]
  rw [map_add,map_mul,sp,map_ofNat,map_ofNat,map_zero,at_complex] at e
  simp only [Nat.cast_zero,zero_add] at e
  change 2+3*(∑ n∈range j,x^(n+1))=0 at e
  have gs : (∑ n∈range j,x^(n+1))*(x-1)=x^(j+1)-x := by
    simp_rw [pow_succ]
    rw [←sum_mul,mul_assoc,mul_comm x (x-1),←mul_assoc,geom_sum_mul]
    ring
  change 3*x^(j+1)=x+2
  linear_combination (x-1)*e-3*gs

theorem node_disk {j : ℕ} (hj : 0 < j) (i : Node j) (σ : Tower j →+* ℂ) :
    ‖σ (point i)‖ ≤ 1 := by
  let x:=σ (point i)
  have eq:=node_identity hj i σ
  change 3*x^(j+1)=x+2 at eq
  by_contra! big
  change 1<‖x‖ at big
  have ne:=congrArg norm eq
  rw [norm_mul,norm_pow] at ne
  have sum:=norm_add_le x (2:ℂ)
  norm_num at ne sum
  have gt : ‖x‖<‖x‖^(j+1) := by
    simpa using pow_lt_pow_right₀ big (show 1<j+1 by omega)
  linarith

theorem integral_node_disk {j : ℕ} (hj : 0<j) (i : Node j) (σ : Tower j →+* ℂ) :
    ‖σ (i:Tower j)‖ ≤ 4 := by
  let x:=σ (point i)
  have eq:=node_identity hj i σ
  change 3*x^(j+1)=x+2 at eq
  have d:=node_disk hj i σ
  change ‖x‖≤1 at d
  have tr:=norm_sub_le (3*x^(j+1)) x
  rw [show 3*x^(j+1)-x=(2:ℂ) by linear_combination eq,norm_mul,norm_pow] at tr
  norm_num at tr
  have hpow : ‖x‖^(j+1)≤‖x‖ := by
    rw [pow_succ];exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) d)
  have pos : (1:ℝ)≤2*‖x‖ := by linarith
  have nz:=fibre_nonzero_root hj (node_eq_int i)
  have eqmul : x*σ (i:Tower j)=2 := by
    change σ (2/(i:Tower j))*σ (i:Tower j)=2
    rw [←map_mul,div_mul_cancel₀ _ nz,map_ofNat]
  have ne:=congrArg norm eqmul
  rw [norm_mul] at ne
  norm_num at ne
  nlinarith [mul_nonneg (show 0≤2*‖x‖-1 by linarith) (norm_nonneg (σ (i:Tower j)))]

theorem escape {m j : ℕ} {z : ℂ} (h : aeval z (jonesSumPolynomial m j)=0)
    {R : ℝ} (one : 1≤R) (size : (j:ℝ)*R^j<(m:ℝ)) : R<‖z‖ := by
  by_contra! hz
  rw [at_complex] at h
  have eq : (m:ℂ)= -(∑ i∈range j,z^(i+1)) := by linear_combination h
  have est := calc
    ‖(m:ℂ)‖ = ‖∑ i∈range j,z^(i+1)‖ := by rw [eq,norm_neg]
    _ ≤ ∑ i∈range j,‖z^(i+1)‖ := norm_sum_le ..
    _ ≤ ∑ _i∈range j,R^j := by
      apply sum_le_sum
      intro i hi
      rw [norm_pow]
      exact (pow_le_pow_left₀ (norm_nonneg _) hz _).trans
        (pow_le_pow_right₀ one (by have := mem_range.mp hi;omega))
    _ = (j:ℝ)*R^j := by simp
  simpa using (not_le_of_gt size) (by simpa using est)

#print axioms node_disk
#print axioms escape
end CunninghamChain.JonesUnitEquations
