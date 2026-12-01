import CunninghamJonesIntegralSquareGaps

/-! Explicit integer evaluation bounds for a polynomial and the square root of its leading part. -/
namespace CunninghamChain.JonesEffectiveSquareGaps
open Polynomial Finset
noncomputable section

theorem sum_bound (p : ℤ[X]) (d H : ℕ) {y : ℤ} (yp : 1≤y)
    (cap : ∀ k < d, (p.coeff k).natAbs≤H) :
    |∑ k∈range d,p.coeff k*y^k| ≤ (d:ℤ)*H*y^(d-1) := by
  apply (Finset.abs_sum_le_sum_abs ..).trans
  have bound (k : ℕ) (hk : k∈range d) : |p.coeff k*y^k|≤(H:ℤ)*y^(d-1) := by
    have low := mem_range.mp hk
    have cf : |p.coeff k|≤(H:ℤ) := by rw [←Int.natCast_natAbs];exact_mod_cast cap k low
    rw [abs_mul,abs_of_nonneg (pow_nonneg (show (0:ℤ)≤y by omega) _)]
    exact mul_le_mul cf (pow_le_pow_right₀ yp (by omega)) (pow_nonneg (by omega) _) (by positivity)
  have h := sum_le_sum bound
  simpa only [sum_const,card_range,nsmul_eq_mul,mul_assoc] using h

theorem small_eval {p : ℤ[X]} {d H : ℕ} (low : p.natDegree < d) {y : ℤ} (yp : 1≤y)
    (cap : ∀ k < d, (p.coeff k).natAbs≤H) :
    |p.eval y|≤(d:ℤ)*H*y^(d-1) := by
  rw [eval_eq_sum_range' low]
  exact sum_bound p d H yp cap

theorem head_eval {p : ℤ[X]} {d H : ℕ} (eq : p.natDegree=d) {y : ℤ} (yp : 1≤y)
    (cap : ∀ k < d, (p.coeff k).natAbs≤H) :
    |p.coeff d*y^d|≤|p.eval y|+(d:ℤ)*H*y^(d-1) := by
  have h := abs_sub (p.eval y) (∑ k∈range d,p.coeff k*y^k)
  have expansion := eval_eq_sum_range (p:=p) y
  rw [eq,sum_range_succ] at expansion
  have id : p.eval y-(∑ k∈range d,p.coeff k*y^k)=p.coeff d*y^d := by rw [expansion];ring
  rw [id] at h
  exact h.trans (add_le_add_right (sum_bound p d H yp cap) _)

theorem nonzero_eval {p : ℤ[X]} (nz : p≠0) {H : ℕ} {y : ℤ} (big : (p.natDegree:ℤ)*H<y)
    (cap : ∀ k < p.natDegree, (p.coeff k).natAbs≤H) : p.eval y≠0 := by
  have yp : 1≤y := by
    have : (0:ℤ)≤(p.natDegree:ℤ)*H := by positivity
    omega
  intro h
  by_cases zero : p.natDegree=0
  · have id := eq_C_of_natDegree_eq_zero zero
    rw [id,eval_C] at h
    exact nz (by rw [id,h,C_0])
  have lc : p.coeff p.natDegree≠0 := leadingCoeff_ne_zero.mpr nz
  have one : 1≤|p.coeff p.natDegree| := by have := abs_pos.mpr lc;omega
  have gt := mul_lt_mul_of_pos_right big (pow_pos (by omega : 0<y) (p.natDegree-1))
  have step : y*y^(p.natDegree-1)=y^p.natDegree := by
    rw [←pow_succ',Nat.sub_add_cancel (Nat.pos_of_ne_zero zero)]
  rw [step] at gt
  have hd := head_eval (p:=p) rfl yp cap
  rw [h,abs_zero,zero_add,abs_mul,abs_of_nonneg (pow_nonneg (show (0:ℤ)≤y by omega) _)] at hd
  linarith [mul_le_mul_of_nonneg_right one (pow_nonneg (by omega : 0≤y) p.natDegree)]

theorem effective_gap {p q : ℤ[X]} {m H T : ℕ} (mp : 0 < m) (eq : q.natDegree=m) (mon : q.Monic)
    (deg : (p-q^2).natDegree < m) (different : p≠q^2) (cq : ∀ k < m,(q.coeff k).natAbs≤H)
    (cr : ∀ k < m,((p-q^2).coeff k).natAbs≤T)
    {y : ℤ} (big : (m:ℤ)*(H+T)<y) : ¬IsSquare (p.eval y) := by
  have yp : 1≤y := by
    have : (0:ℤ)≤(m:ℤ)*(H+T) := by positivity
    omega
  have low := head_eval eq yp cq
  have lead : q.coeff m=1 := eq ▸ mon
  rw [lead,one_mul,abs_of_nonneg (pow_nonneg (show (0:ℤ)≤y by omega) _)] at low
  have high := small_eval deg yp cr
  have gap := mul_lt_mul_of_pos_right big (pow_pos (by omega : 0<y) (m-1))
  rw [←pow_succ',Nat.sub_add_cancel mp] at gap
  have close : |(p-q^2).eval y| < |q.eval y| := by nlinarith only [low,high,gap]
  rintro ⟨z,hit⟩
  have e : p.eval y=z^2 := by simpa only [sq] using hit
  rw [eval_sub,eval_pow,e] at close
  have same := JonesQuadraticShifts.square_gap_rigid z (q.eval y) close
  have nz := sub_ne_zero.mpr different
  have sz : (((p-q^2).natDegree:ℕ):ℤ)*T<y := by
    have d : (((p-q^2).natDegree:ℕ):ℤ) ≤ m := by exact_mod_cast deg.le
    have h := mul_le_mul_of_nonneg_right d (show (0:ℤ)≤T by positivity)
    nlinarith [mul_nonneg (show (0:ℤ) ≤ m by positivity) (show (0:ℤ)≤H by positivity)]
  apply nonzero_eval nz sz (fun k hk => cr k (hk.trans deg))
  rw [eval_sub,eval_pow,e,same,sub_self]

#print axioms effective_gap
end
end CunninghamChain.JonesEffectiveSquareGaps
