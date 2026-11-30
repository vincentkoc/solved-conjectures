import Green39PowerSliceSizes
import Green39TripleEntropy

/-! # Short subset-sum descriptions on any fixed power slice -/

open Real Filter Topology Green39PowerSliceSizes Green39TripleEntropy

namespace Green39GeneratorBudgets

noncomputable def length (r : ℕ) (u z : ℝ) : ℕ := ⌈exp (u*z)⌉₊+r

noncomputable def growth (r : ℕ) (d z : ℝ) : ℝ := (d*z)^(1/((2*r-1:ℕ):ℝ))

theorem powers {r : ℕ} {d z : ℝ} (rp : 0<r) (dp : 0<d) (one : d≤1) (zp : 1≤z) :
    0≤growth r d z ∧ growth r d z ≤ z ∧ (growth r d z)^(2*r-1)=d*z := by
  let e := 2*r-1
  have he : 1≤e := by dsimp [e];omega
  have nn : 0≤d*z := mul_nonneg dp.le (zero_le_one.trans zp)
  have hreal : (1:ℝ) ≤ e := by exact_mod_cast he
  have unit : 1/(e:ℝ)≤1 := (div_le_one (zero_lt_one.trans_le hreal)).mpr hreal
  refine ⟨rpow_nonneg nn _,?_,?_⟩
  · change (d*z)^(1/(e:ℝ))≤z
    calc
      _ ≤ z^(1/(e:ℝ)) := rpow_le_rpow nn (by simpa only [one_mul] using mul_le_mul_of_nonneg_right one (zero_le_one.trans zp)) (by positivity)
      _ ≤ z^((1:ℝ)) := rpow_le_rpow_of_exponent_le zp unit
      _ = z := rpow_one _
  · change ((d*z)^(1/(e:ℝ)))^e=d*z
    rw [←rpow_natCast,←rpow_mul nn,one_div,inv_mul_cancel₀ (ne_of_gt (zero_lt_one.trans_le hreal)),rpow_one]

theorem choose_cost {r : ℕ} {θ u : ℝ} (gap : 0<(r:ℝ)*u-(1-θ)) :
    ∀ᶠ z : ℝ in atTop, z^r*exp ((1-θ)*z) < ((length r u z+1).choose r:ℝ) := by
  have f : 0<(r.factorial:ℝ) := by positivity
  filter_upwards [polynomial_domination (C:=2*r.factorial) gap (by positivity) r,eventually_ge_atTop (1:ℝ)] with z saved zz
  let L := length r u z
  have lx : exp (u*z) ≤ ((L+1+1-r:ℕ):ℝ) := by
    have eq : L+1+1-r=⌈exp (u*z)⌉₊+2 := by dsimp [L,length];omega
    rw [eq,Nat.cast_add,Nat.cast_ofNat]
    linarith only [Nat.le_ceil (exp (u*z))]
  have comb := Nat.pow_le_choose (α:=ℝ) r (L+1)
  have fact : (exp (u*z))^r/r.factorial ≤ ((L+1).choose r:ℝ) :=
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (exp_nonneg _) lx r) f.le).trans comb
  apply lt_of_lt_of_le _ fact
  apply (lt_div_iff₀ f).mpr
  have eq : (exp (u*z))^r=exp (((r:ℝ)*u-(1-θ))*z)*exp ((1-θ)*z) := by
    rw [←exp_nat_mul,←exp_add];congr 1;ring
  rw [eq]
  have zpos := pow_pos (zero_lt_one.trans_le zz) r
  have gain : (r.factorial:ℝ)*z^r < exp (((r:ℝ)*u-(1-θ))*z) := by
    nlinarith only [saved,mul_pos f zpos]
  nlinarith only [mul_lt_mul_of_pos_right gain (exp_pos ((1-θ)*z))]

theorem entropy {r : ℕ} {u : ℝ} (up : 0<u) :
    ∀ᶠ z : ℝ in atTop, ∀ N : ℕ, 2≤N → exp z=(N:ℝ) →
      (((length r u z+1)*N^(length r u z):ℕ):ℝ) ≤ exp (6*exp (u*z)*z) := by
  have top := tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop up)
  filter_upwards [top.eventually_ge_atTop (r:ℝ),eventually_ge_atTop (1:ℝ)] with z large zz
  intro N two eq
  let L := length r u z
  have zpos := zero_le_one.trans zz
  have large' : (r:ℝ)≤exp (u*z) := large
  have min_one : 1≤exp (u*z) := one_le_exp (mul_nonneg up.le zpos)
  have bound : (L:ℝ)≤3*exp (u*z) := by
    dsimp [L,length];push_cast
    linarith only [Nat.ceil_lt_add_one (exp_nonneg (u*z)),large',min_one]
  have line : L+1≤N^L := (Nat.succ_le_of_lt (Nat.lt_two_pow_self (n:=L))).trans (Nat.pow_le_pow_left two L)
  have both := Nat.mul_le_mul_right (N^L) line
  have both' : (((L+1)*N^L:ℕ):ℝ) ≤ (N:ℝ)^L*(N:ℝ)^L := by exact_mod_cast both
  apply both'.trans
  rw [←eq,←exp_nat_mul,←exp_add]
  apply exp_le_exp.mpr
  nlinarith only [mul_le_mul_of_nonneg_right bound zpos]

#print axioms powers
#print axioms choose_cost
#print axioms entropy

end Green39GeneratorBudgets
