import Mathlib

/-! # Converting the actual square-root slice into quotient occupancy -/

open Filter Topology Real

namespace Green39SquareFactorSlice

def sample (q l : ℕ) : ℕ := (q*(q*l)).sqrt

theorem sqrt_size (q l : ℕ) :
    sqrt ((q*(q*l):ℕ):ℝ)=(q:ℝ)*sqrt l := by
  push_cast
  rw [←mul_assoc,←sq,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (Nat.cast_nonneg _)]

theorem between (q l : ℕ) : (sample q l:ℝ) ≤ (q:ℝ)*sqrt l ∧ (q:ℝ)*sqrt l < sample q l+1 := by
  rw [←sqrt_size, sample,←Real.nat_floor_real_sqrt_eq_nat_sqrt]
  exact ⟨Nat.floor_le (Real.sqrt_nonneg _),Nat.lt_floor_add_one _⟩

theorem fit {q l : ℕ} (qp : 0 < q) (large : 4 ≤ l) :
    q < sample q l ∧ sample q l ≤ q*l := by
  obtain ⟨low,high⟩ := between q l
  have qr : (1:ℝ) ≤ q := by exact_mod_cast qp
  have four : (4:ℝ) ≤ l := by exact_mod_cast large
  have nonneg := Real.sqrt_nonneg (l:ℝ)
  have sq := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) l)
  have lower : 2 ≤ sqrt (l:ℝ) := by nlinarith only [sq,four,nonneg]
  have upper : sqrt (l:ℝ) ≤ l := by nlinarith only [sq,lower,sq_nonneg (sqrt (l:ℝ)-1)]
  constructor
  · by_contra! h
    have leq : (sample q l:ℝ) ≤ q := by exact_mod_cast h
    nlinarith only [mul_le_mul_of_nonneg_left lower (Nat.cast_nonneg (α:=ℝ) q),high,leq,qr]
  · exact_mod_cast low.trans (mul_le_mul_of_nonneg_left upper (Nat.cast_nonneg (α:=ℝ) q))

theorem rounding {q l : ℕ→ℕ} (high : Tendsto q atTop atTop) :
    Tendsto (fun j => (sample (q j) (l j):ℝ)/q j-sqrt (l j)) atTop (𝓝 0) := by
  have low : Tendsto (fun j => -(1/(q j:ℝ))) atTop (𝓝 0) := by
    simpa only [neg_zero,Function.comp_apply] using (tendsto_const_nhds.div_atTop (a:=(1:ℝ)) ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp high)).neg
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds _ _
  · filter_upwards [high.eventually_ge_atTop 1] with j qp
    have pos : (0:ℝ) < q j := by exact_mod_cast qp
    have e := (between (q j) (l j)).2
    apply le_of_mul_le_mul_right _ pos
    field_simp
    linarith only [e,mul_comm (q j:ℝ) (sqrt (l j))]
  · filter_upwards [high.eventually_ge_atTop 1] with j qp
    have pos : (0:ℝ) < q j := by exact_mod_cast qp
    exact sub_nonpos.mpr ((div_le_iff₀ pos).mpr (by simpa only [mul_comm] using (between (q j) (l j)).1))

#print axioms sqrt_size
#print axioms fit
#print axioms rounding

end Green39SquareFactorSlice
