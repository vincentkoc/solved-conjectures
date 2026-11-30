import Green51RankOverlapFractions

/-! # Normalized overlap bounds in terms of the expected number of surviving graphs -/

open scoped Pointwise

namespace Green51FixedCodimensionFlats
open Real

noncomputable def graphMean (n r k : ℕ) : ℝ := (2:ℝ)^(r*n)*(clear r)^k

theorem ratio_nonneg (r l : ℕ) : 0≤ ratio r l := by
  have h : (1:ℝ)≤2^l := one_le_pow₀ (by norm_num)
  unfold ratio
  positivity

theorem one_correlation {r l : ℕ} (hr : 0< r) (hl : l≤ r) :
    (clear r)^((l:ℝ)/r)*ratio r l≤1 := by
  have cp := clear_pos hr
  have powpos := rpow_pos_of_pos cp ((l:ℝ)/r)
  have id : (2:ℝ)^r/((2:ℝ)^r-1)=(clear r)⁻¹ := by
    unfold clear
    have nz := (sub_pos.mpr (codomain_power_pos hr)).ne'
    field_simp
  have h := overlap_interpolates hr hl
  rw [id,inv_rpow cp.le] at h
  calc
    _ ≤ (clear r)^((l:ℝ)/r)*((clear r)^((l:ℝ)/r))⁻¹ := mul_le_mul_of_nonneg_left h powpos.le
    _ = 1 := mul_inv_cancel₀ powpos.ne'

theorem expected_pos (n k : ℕ) {r : ℕ} (hr : 0< r) : 0< graphMean n r k :=
  mul_pos (by positivity) (pow_pos (clear_pos hr) _)

theorem normalized_overlap (n k : ℕ) {r l : ℕ} (hr : 0< r) (hl : l≤ r) :
    (graphMean n r k)^((l:ℝ)/r)*(ratio r l)^k≤(2:ℝ)^(n*l) := by
  let a : ℝ := (l:ℝ)/r
  have nz : (r:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hr)
  have id : ((2:ℝ)^(r*n))^a=(2:ℝ)^(n*l) := by
    rw [←Real.rpow_natCast (2:ℝ) (r*n),←Real.rpow_mul (by norm_num : 0≤(2:ℝ))]
    rw [show ((r*n:ℕ):ℝ)*a=((n*l:ℕ):ℝ) by push_cast;dsimp [a];field_simp <;> ring,Real.rpow_natCast]
  have cp := (clear_pos hr).le
  have rearr : ((clear r)^k)^a=((clear r)^a)^k := by
    rw [←Real.rpow_natCast (clear r) k,←Real.rpow_mul cp,←Real.rpow_mul_natCast cp]
    congr 1
    ring
  have bn : 0≤(clear r)^a*ratio r l := mul_nonneg (rpow_nonneg cp _) (ratio_nonneg ..)
  have h := pow_le_pow_left₀ bn (one_correlation hr hl) k
  rw [one_pow,mul_pow] at h
  change ((2:ℝ)^(r*n)*(clear r)^k)^a*(ratio r l)^k≤_
  rw [mul_rpow (by positivity) (pow_nonneg cp _),id,rearr,mul_assoc]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h (show (0:ℝ)≤2^(n*l) by positivity)

end Green51FixedCodimensionFlats

#print axioms Green51FixedCodimensionFlats.ratio_nonneg
#print axioms Green51FixedCodimensionFlats.one_correlation
#print axioms Green51FixedCodimensionFlats.expected_pos
#print axioms Green51FixedCodimensionFlats.normalized_overlap
