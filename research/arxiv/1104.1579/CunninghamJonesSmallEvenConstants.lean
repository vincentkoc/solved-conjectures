import CunninghamJonesFactorConstantCertificate
import CunninghamJonesDegreeDeficit
import CunninghamJonesSlopeConstantBounds

/-! A uniform forbidden range for even factor constants, including degrees below the diagonal. -/
namespace CunninghamChain.JonesDiscriminant
open Polynomial JonesDyadic
open scoped Polynomial

theorem factor_degree_deficit {t j : ℕ} (ht : 3≤t) (ho : Odd t) (hne : j≠t)
    {A : ℤ[X]} (hA : EvenIrreducible t j A) :
    (min t j+1-A.natDegree)^2 ≤
      8*(min t j+1)*(Nat.log 2 (min t j+1)+Nat.log 2 (A.coeff 0).natAbs+3)+9 :=
  deficit_square (fun _ hk => factor_constant_certificate ht ho hne hA hk)

private theorem degree_cost {t j e : ℕ} (ht : 3≤t) (ho : Odd t)
    {A : ℤ[X]} (hA : EvenIrreducible t j A) (cap : (A.coeff 0).natAbs≤2^e) :
    (t-2)*A.natDegree ≤ (j+1)*e := by
  have h := (JonesSlope.constant_bounds ht ho hA.1 hA.2.2.1).1
  have b := h.trans (Nat.pow_le_pow_left cap (j+1))
  rw [←pow_mul,mul_comm e (j+1)] at b
  exact (pow_le_pow_iff_right₀ (by decide : 1<(2:ℕ))).mp b

/-- An even irreducible factor of a polynomial below the diagonal must have a large constant. -/
theorem parameter_le_constant_bits_sq {t j e : ℕ} (ht : 3≤t) (ho : Odd t) (hj : j<t)
    {A : ℤ[X]} (hA : EvenIrreducible t j A) (cap : (A.coeff 0).natAbs≤2^e) :
    t ≤ e^2+2*e+2 := by
  let d := A.natDegree
  have dp : 0<d := Nat.pos_of_ne_zero fun h =>
    hA.2.1.not_isUnit ((hA.1.natDegree_eq_zero.mp h) ▸ isUnit_one)
  have b := constant_bit_constraint ht ho hj.ne hA cap
  rw [min_eq_right hj.le] at b
  have cost := degree_cost ht ho hA cap
  have est : (t-2)*d ≤ (e^2+2*e)*d := by
    calc
      _ ≤ (j+1)*e := cost
      _ ≤ (2*d+e)*e := Nat.mul_le_mul_right _ b
      _ ≤ _ := by nlinarith only [Nat.mul_le_mul_left (e^2) (show 1≤d from dp)]
  have := Nat.le_of_mul_le_mul_right est dp
  omega

/-- The cost of the complementary degree is explicit above the diagonal, at every parameter. -/
theorem quadratic_degree_window {t j e : ℕ} (ht : 3≤t) (ho : Odd t) (hj : t<j)
    {A : ℤ[X]} (hA : EvenIrreducible t j A) (cap : (A.coeff 0).natAbs≤2^e) :
    ((t-2)*(t+1)-(j+1)*e)^2 ≤ (t-2)^2*(8*(t+1)*(Nat.log 2 (t+1)+e+3)+9) := by
  have sq := factor_degree_deficit ht ho hj.ne' hA
  rw [min_eq_left hj.le] at sq
  have cost := degree_cost ht ho hA cap
  have gap : (t-2)*(t+1)-(j+1)*e ≤ (t-2)*(t+1-A.natDegree) := by
    rw [Nat.mul_sub]
    omega
  have bits := Nat.log_mono_right (b:=2) cap
  rw [Nat.log_pow (by decide : 1<2)] at bits
  calc
    _ ≤ ((t-2)*(t+1-A.natDegree))^2 := Nat.pow_le_pow_left gap 2
    _ = _ := mul_pow ..
    _ ≤ _ := Nat.mul_le_mul_left _ (sq.trans (by gcongr))

#print axioms factor_degree_deficit
#print axioms parameter_le_constant_bits_sq
#print axioms quadratic_degree_window
end CunninghamChain.JonesDiscriminant
