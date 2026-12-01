import CunninghamJonesArchimedeanRoots
import CunninghamJonesCloseProductRatio

/-! At a large parameter, every proper monic factor has nearly equal complex node values. -/
namespace CunninghamChain.JonesUnitEquations
open Polynomial
open scoped Polynomial

theorem root_scale {b j t : ℕ} (ht : b*j+j+1≤t) (odd : Odd t) :
    (j:ℝ)*((2:ℝ)^b)^j < (jonesConstant t:ℝ) := by
  have sm : j*2^(b*j)≤2^(b*j+j) := by
    rw [pow_add,mul_comm]
    exact Nat.mul_le_mul_left _ j.lt_two_pow_self.le
  have v:=Nat.pow_le_pow_right (n:=2) (by decide) ht
  rw [pow_succ] at v
  have c:=three_constant odd
  have out : j*(2^b)^j<jonesConstant t := by rw [←pow_mul];omega
  exact_mod_cast out

theorem close_factor {b j t : ℕ} (hb : 2≤b) (hj : 0<j) (ht : b*j+j+1≤t) (odd : Odd t)
    {A B : ℤ[X]} (mon : A.Monic) (fac : A*B=jonesSumPolynomial (jonesConstant t) j)
    (i h : Node j) (σ : Tower j →+* ℂ) :
    ‖σ (aeval (point i) A/aeval (point h) A)-1‖ ≤ 4/2^b*((2:ℝ)^A.natDegree-1) := by
  let P:=A.map (Int.castRingHom ℂ)
  have far (z : ℂ) (hz : z∈P.roots) : (2:ℝ)^b≤‖z‖ := by
    have za : P.eval z=0:=(mem_roots (mon.map (Int.castRingHom ℂ)).ne_zero).mp hz
    have hA : aeval z A=0 := by simpa [P,eval_map,aeval_def,algebraMap_int_eq] using za
    have hP : aeval z (jonesSumPolynomial (jonesConstant t) j)=0 := by rw [←fac,map_mul,hA,zero_mul]
    exact (escape hP (one_le_pow₀ (by norm_num)) (root_scale ht odd)).le
  have r:=polynomial_ratio (mon.map (Int.castRingHom ℂ))
    (show (4:ℝ)≤2^b by exact_mod_cast (Nat.pow_le_pow_right (n:=2) (by decide) hb))
    (node_disk hj i σ) (node_disk hj h σ) far
  rw [mon.natDegree_map] at r
  rw [map_div₀]
  have fEq : algebraMap ℤ (Tower j)=Int.castRingHom (Tower j) := Subsingleton.elim ..
  simpa only [eval_map,aeval_def,fEq,ringHom_eval₂_intCastRingHom] using r

#print axioms close_factor
end CunninghamChain.JonesUnitEquations
