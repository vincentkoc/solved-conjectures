import GoormaghtighFixedPairCount

/-! # Fixed-exponent finiteness and all Goormaghtigh values -/

namespace Goormaghtigh.FixedLengths
open Finset Filter Real

/-- Conditional on fixed-length finiteness, the entire original counting function is subpower. -/
theorem all_cutoffs (h : FixedPairBound) (ε : ℝ) (he : 0<ε) : ∀ᶠ X : ℝ in atTop,
    ((allValues ⌊X⌋₊).card:ℝ) ≤ X^ε := by
  classical
  obtain ⟨m,hm⟩ := exists_nat_gt (2/ε)
  have mp : (0:ℝ) < m := (div_pos (by norm_num) he).trans hm
  have mn : 0 < m := by exact_mod_cast mp
  let r := 2/(m:ℝ)
  have delta : 0<ε-r := by
    apply sub_pos.mpr
    exact (div_lt_iff₀ mp).mpr (by linarith only [(div_lt_iff₀ he).mp hm])
  have grow := tendsto_rpow_atTop (inv_pos.mpr mp)
  obtain ⟨t,ht⟩ := eventually_atTop.mp (power_count h m mn)
  filter_upwards [eventually_ge_atTop (1:ℝ),grow.eventually_ge_atTop (t:ℝ),
    (tendsto_rpow_atTop delta).eventually_ge_atTop 12] with X hx large absorb
  let z := X^((m:ℝ)⁻¹)
  let T := ⌈z⌉₊
  have z1 : 1 ≤ z := one_le_rpow hx (inv_pos.mpr mp).le
  have zT : z≤(T:ℝ) := Nat.le_ceil _
  have tT : t ≤ T := by exact_mod_cast large.trans zT
  have Tz : (T:ℝ)≤2*z := by
    have := Nat.ceil_lt_add_one (zero_le_one.trans z1)
    dsimp [T];linarith
  have cap : ⌊X⌋₊ ≤ T^m := by
    have xr : X≤(T:ℝ)^m := (rpow_inv_natCast_pow (zero_le_one.trans hx) mn.ne').symm.le.trans
      (pow_le_pow_left₀ (zero_le_one.trans z1) zT m)
    exact_mod_cast (Nat.floor_le (zero_le_one.trans hx)).trans xr
  have sub : allValues ⌊X⌋₊ ⊆ allValues (T^m) := by
    intro n hn
    obtain ⟨hi,sol⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans cap⟩,sol⟩
  have zz : z^2=X^r := by
    dsimp [z,r];rw [div_eq_inv_mul]
    convert (rpow_mul_natCast (zero_le_one.trans hx) ((m:ℝ)⁻¹) 2).symm using 1 <;> norm_num
  calc
    _ ≤ 3*(T:ℝ)^2 := by exact_mod_cast (card_le_card sub).trans (ht T tT)
    _ ≤ 3*(2*z)^2 := by gcongr
    _ = 12*X^r := by rw [←zz];ring
    _ ≤ X^(ε-r)*X^r := by gcongr
    _ = X^ε := by rw [←rpow_add (zero_lt_one.trans_le hx)];congr 1;ring

end Goormaghtigh.FixedLengths

#print axioms Goormaghtigh.FixedLengths.all_cutoffs
