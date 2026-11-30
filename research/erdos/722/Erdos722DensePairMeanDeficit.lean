import Erdos722OddMeanErrorAlgebra
import Erdos722DensePeriodicBlockBound
import Erdos722OrientedSourceCensus

/-! The loss in the source-pair and target-pair censuses has smaller
degree than the product. The stabilizer exponent works for even sizes. -/

namespace Erdos722.DenseRegularCollisions
open Finset OddRegularPoisson PoissonOverlap
open scoped Classical
noncomputable section

def meanRemainder (v r k : ℕ) : ℝ :=
  (((k:ℝ)+k^2)*(v:ℝ)^(2*r)*(v.choose k:ℝ) + (v:ℝ)^(2*r+2+k/2)) /
    (2*(v.choose k:ℝ)*((v-k).choose k:ℝ))

theorem raw_mean_remainder {r k v d p t : ℕ} (rank : 0<r) (fits : 2*k≤v) (cap : d≤v^r)
    (src : 2*p≤d^2) (omitPairs : d^2≤2*p+d*(k*v^(r-1)))
    (dst : t≤v.choose k*v) (omitImages : v.choose k*v≤t+(v.choose k*k^2+v^2*v^(k/2))) :
    |(d:ℝ)^2*v/(2*((v-k).choose k:ℝ))-(p:ℝ)*t/((v.choose k:ℝ)*((v-k).choose k:ℝ))| ≤
      meanRemainder v r k := by
  let A := v.choose k
  let B := (v-k).choose k
  have ap : 0<(A:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have bp : 0<(B:ℝ) := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have square : d^2≤v^(2*r) := (Nat.pow_le_pow_left cap 2).trans_eq (by rw [←pow_mul]; ring_nf)
  obtain ⟨lo,up⟩ := pair_product_loss src omitPairs dst omitImages square
  have cut : d*(k*v^(r-1))*(A*v)≤k*v^(2*r)*A := calc
    _≤v^r*(k*v^(r-1))*(A*v) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ cap)
    _=k*(v^r*(v^(r-1)*v))*A := by ring
    _=_ := by rw [←pow_succ, show r-1+1=r by omega, ←pow_add, ←two_mul]
  have hi : d^2*(A*v)≤2*p*t+((k+k^2)*v^(2*r)*A+v^(2*r+2+k/2)) := calc
    _ ≤ 2*p*t+(d*(k*v^(r-1))*(A*v)+v^(2*r)*(A*k^2+v^2*v^(k/2))) := up
    _ ≤ 2*p*t+(k*v^(2*r)*A+v^(2*r)*(A*k^2+v^2*v^(k/2))) :=
      Nat.add_le_add_left (Nat.add_le_add_right cut _) _
    _ = _ := by rw [pow_add v (2*r+2), pow_add v (2*r)]; ring
  have lower : 2*(p:ℝ)*t≤(d:ℝ)^2*((A:ℝ)*v) := by exact_mod_cast lo
  have upper : (d:ℝ)^2*((A:ℝ)*v) ≤ 2*p*t+(((k:ℝ)+k^2)*(v:ℝ)^(2*r)*A+(v:ℝ)^(2*r+2+k/2)) := by
    exact_mod_cast hi
  change |(d:ℝ)^2*v/(2*(B:ℝ))-(p:ℝ)*t/((A:ℝ)*B)| ≤
    (((k:ℝ)+k^2)*(v:ℝ)^(2*r)*A+(v:ℝ)^(2*r+2+k/2))/(2*(A:ℝ)*B)
  have id : (d:ℝ)^2*v/(2*(B:ℝ))-(p:ℝ)*t/((A:ℝ)*B) =
      ((d:ℝ)^2*((A:ℝ)*v)-2*p*t)/(2*(A:ℝ)*B) := by field_simp
  rw [id, abs_of_nonneg (div_nonneg (sub_nonneg.mpr lower) (by positivity))]
  exact div_le_div_of_nonneg_right (by linarith only [upper]) (by positivity)

#print axioms meanRemainder
#print axioms raw_mean_remainder
end
end Erdos722.DenseRegularCollisions
