import Mathlib.Tactic

/-! # Scale conditions for a fixed binary seed and sparse omissions -/

open scoped Pointwise

open Filter
open scoped Topology

namespace Green51MaskLift

private theorem base_pow (a : ℕ) (x : ℝ) :
    ((2 : ℝ)^a)^x = (2 : ℝ)^((a : ℝ)*x) := by
  rw [Real.rpow_mul (by norm_num),Real.rpow_natCast]

private theorem small_power {m k d : ℕ} {ε : ℝ} (kp : 0 < k) (large : 2*k ≤ m)
    (gain : 1 < (k : ℝ)*ε) (bd : (d : ℝ) ≤ (2 : ℝ)^((m : ℝ)/2-ε*m)) :
    (2*d)^k ≤ (2^((m+2)/2))^(k-1) := by
  let u := (m+2)/2
  have lower : m ≤ 2*u := by dsimp [u];omega
  have hU : (m : ℝ) ≤ 2*(u : ℝ) := by exact_mod_cast lower
  have hM : 2*(k : ℝ) ≤ m := by exact_mod_cast large
  have hK : ((k-1 : ℕ) : ℝ) = (k : ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  have lin : (1+(m : ℝ)/2-ε*m)*(k : ℝ) ≤ (u : ℝ)*(k-1 : ℝ) := by
    have pos : 0 ≤ (k : ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ k by omega))
    nlinarith [mul_nonneg (sub_nonneg.mpr hU) pos,
      mul_le_mul_of_nonneg_right gain.le (show 0 ≤ (m : ℝ) by positivity)]
  have add : (2 : ℝ)*d ≤ (2 : ℝ)^(1+(m : ℝ)/2-ε*m) := by
    rw [add_sub_assoc,Real.rpow_add (by norm_num),Real.rpow_one]
    exact mul_le_mul_of_nonneg_left bd (by norm_num)
  have cap : ((2 : ℝ)*d)^k ≤ ((2 : ℝ)^u)^(k-1) := by
    calc _ ≤ ((2 : ℝ)^(1+(m : ℝ)/2-ε*m))^k := pow_le_pow_left₀ (by positivity) add _
         _ = (2 : ℝ)^((1+(m : ℝ)/2-ε*m)*(k : ℝ)) := by
            rw [Real.rpow_mul (by norm_num),Real.rpow_natCast]
         _ ≤ (2 : ℝ)^((u : ℝ)*(k-1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) lin
         _ = _ := by rw [←hK,Real.rpow_mul (by norm_num),Real.rpow_natCast,Real.rpow_natCast]
  exact_mod_cast cap

private theorem spare_power {m k R d : ℕ} {ε : ℝ}
    (budget : (6*k*R^3+1 : ℕ) ≤ ε*m)
    (bd : (d : ℝ) ≤ (2 : ℝ)^((m : ℝ)/2-ε*m)) :
    d*R^3*(6*k*2^((m+2)/2)) ≤ 2^m := by
  let u := (m+2)/2
  let C := 6*k*R^3
  have up : 2*u ≤ m+2 := by dsimp [u];omega
  have hU : 2*(u : ℝ) ≤ m+2 := by exact_mod_cast up
  have hB : (C : ℝ)+1 ≤ ε*m := by exact_mod_cast budget
  have hf : (C : ℝ) ≤ (2 : ℝ)^(C : ℝ) := by
    rw [Real.rpow_natCast];exact_mod_cast (Nat.lt_two_pow_self (n := C)).le
  have cap : (d : ℝ)*(C : ℝ)*(2 : ℝ)^u ≤ (2 : ℝ)^m := by
    calc _ ≤ (2 : ℝ)^((m : ℝ)/2-ε*m)*(2 : ℝ)^(C:ℝ)*(2 : ℝ)^(u:ℝ) := by
            rw [Real.rpow_natCast (2:ℝ) u]
            gcongr
         _ = (2 : ℝ)^((m : ℝ)/2-ε*m+C+u) := by
            rw [Real.rpow_add (by norm_num),Real.rpow_add (by norm_num)]
         _ ≤ (2 : ℝ)^(m:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
         _ = _ := Real.rpow_natCast _ _
  have out : d*C*2^u ≤ 2^m := by exact_mod_cast cap
  convert out using 1 <;> dsimp [C,u] <;> ring

theorem scale_budget (b R : ℕ) (largeR : 2 ≤ R) {ε : ℝ} (pos : 0 < ε) :
    ∃ k : ℕ,0 < k ∧ ∀ᶠ m : ℕ in atTop,∀ d : ℕ,
      (d : ℝ) ≤ ((2 : ℝ)^(b+2*m))^(1/4-ε) →
      d+R ≤ 2^m ∧ (2*d)^k ≤ (2^((m+2)/2))^(k-1) ∧
        (24*k)^(3*k) < 2^((m+2)/2) ∧ d*R^3*(6*k*2^((m+2)/2)) ≤ 2^m := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/ε)
  have gain : 1 < (k : ℝ)*ε := (div_lt_iff₀ pos).mp hk
  have kp : 0 < k := by
    by_contra! h
    norm_num [show k=0 by omega] at gain
  obtain ⟨M,hM⟩ := exists_nat_gt (((b : ℝ)+6*k*R^3+2)/ε)
  have start : (b : ℝ)+6*k*R^3+2 < (M : ℝ)*ε := (div_lt_iff₀ pos).mp hM
  refine ⟨k,kp,?_⟩
  filter_upwards [eventually_ge_atTop M,eventually_ge_atTop (2*k),
    eventually_ge_atTop (2*((24*k)^(3*k)+1)),eventually_ge_atTop (2*R)] with m hm mk ms mr
  intro d h
  have em : (b : ℝ)+6*k*R^3+2 ≤ (m : ℝ)*ε :=
    start.le.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) pos.le)
  have bpos : 0 ≤ (b : ℝ) := by positivity
  have bd : (d : ℝ) ≤ (2 : ℝ)^((m : ℝ)/2-ε*m) := by
    rw [base_pow] at h
    apply h.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    push_cast
    nlinarith [mul_nonneg bpos pos.le,show 0 ≤ (6:ℝ)*k*R^3 by positivity]
  have budget : (6*k*R^3+1 : ℕ) ≤ ε*m := by push_cast;linarith
  have spare := spare_power budget bd
  have growth := Nat.lt_two_pow_self (n := (m+2)/2)
  have scale : (24*k)^(3*k) < 2^((m+2)/2) := by omega
  have twoR : 2*R ≤ 2^m := mr.trans (Nat.lt_two_pow_self (n := m)).le
  have factor : 2 ≤ R^3*(6*k*2^((m+2)/2)) := by
    have f : 0 < 6*k*2^((m+2)/2) := by positivity
    have v := Nat.pow_le_pow_left largeR 3
    exact (show 2 ≤ R^3 by omega).trans (Nat.le_mul_of_pos_right _ f)
  have twoD : 2*d ≤ 2^m := by
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul_left d factor).trans (by rwa [Nat.mul_assoc] at spare)
  exact ⟨by omega,small_power kp mk gain bd,scale,spare⟩

end Green51MaskLift

#print axioms Green51MaskLift.scale_budget
