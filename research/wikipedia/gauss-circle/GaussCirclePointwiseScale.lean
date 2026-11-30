import GaussCircleMonotoneBracket
/-! The radius-cubed scale balances the area displacement with the Fourier error. -/
noncomputable section
open MeasureTheory Real Filter Asymptotics
open scoped Topology
namespace GaussCircleProblem.GaussianBracket

theorem scale {R : ℝ} (large : 8 ≤ R) :
    ∃ m : ℕ,∃ δ : ℝ,1 ≤ m ∧ 0 < δ ∧ δ ≤ 1 ∧ δ^2*(m:ℝ)^2=4 ∧
      R*δ ≤ 2*R^(2/3:ℝ) ∧ √(R+1)*√(m:ℝ) ≤ 2*R^(2/3:ℝ) := by
  let u := R^(1/3:ℝ)
  have rp : 0 < R := by linarith
  have up : 0 < u := Real.rpow_pos_of_pos rp _
  have cube : u^3=R := by
    dsimp [u]
    rw [←Real.rpow_natCast _ 3,←Real.rpow_mul rp.le]
    norm_num
  have square : u^2=R^(2/3:ℝ) := by
    dsimp [u]
    rw [←Real.rpow_natCast _ 2,←Real.rpow_mul rp.le]
    norm_num
  have two : 2 ≤ u := by
    by_contra! h
    have h' := pow_lt_pow_left₀ h up.le (by decide : 3≠0)
    norm_num at h'
    linarith
  let m := ⌈u⌉₊
  have below : u ≤ (m:ℝ) := Nat.le_ceil _
  have above : (m:ℝ) ≤ u+1 := (Nat.ceil_lt_add_one up.le).le
  have mp : 0 < (m:ℝ) := lt_of_lt_of_le up below
  have mpos : 1 ≤ m := by exact_mod_cast (show 1 ≤ (m:ℝ) by linarith)
  refine ⟨m,2/(m:ℝ),mpos,by positivity,(div_le_iff₀ mp).mpr (by linarith),?_,?_,?_⟩
  · field_simp;ring
  · rw [←square,←mul_div_assoc,div_le_iff₀ mp]
    nlinarith [mul_le_mul_of_nonneg_left below (sq_nonneg u)]
  · rw [←square,←Real.sqrt_mul (by linarith),Real.sqrt_le_left (by positivity)]
    have h := mul_le_mul_of_nonneg_left above (show 0 ≤ R+1 by linarith)
    have uu : 0 ≤ u^3*(u-1) := mul_nonneg (by positivity) (by linarith)
    have uv : 0 ≤ (u^2+u+1)*(u-1) := mul_nonneg (by positivity) (by linarith)
    rw [←cube] at h
    nlinarith [sq_nonneg u]

theorem pointwise {F : ℝ → ℝ} (mono : Monotone F) {D : ℝ} (Dpos : 0 ≤ D)
    (base : ∀ δ : ℝ,0 < δ → δ ≤ 1 → Integrable (weight δ) ∧ (∫ u,weight δ u)=1 ∧
      ∀ R : ℝ,Integrable fun u => weight δ u*F (R+u))
    (inputs : ∀ (m : ℕ) (δ R : ℝ),1 ≤ m → 0 < δ → δ ≤ 1 → δ^2*(m:ℝ)^2=4 → 2 ≤ R →
      |average δ F R-π*R^2| ≤ D+52*√R*√(m:ℝ)) :
    (fun R => F R-π*R^2) =O[atTop] (fun R : ℝ => R^(2/3:ℝ)) := by
  let c := Real.exp (-π)
  have cp : 0 ≤ c := (Real.exp_pos _).le
  have ch : c ≤ 1/2 := by
    have h := Real.add_one_le_exp π
    dsimp [c]
    rw [Real.exp_neg,inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    norm_num
    linarith [Real.pi_gt_three]
  apply Asymptotics.IsBigO.of_bound (4*(D+104)+10*π)
  filter_upwards [eventually_ge_atTop (8:ℝ)] with R large
  obtain ⟨m,δ,mp,dp,d1,ww,dis,freq⟩ := scale large
  let X := R^(2/3:ℝ)
  have X1 : 1 ≤ X := Real.one_le_rpow (by linarith) (by norm_num)
  let L := (D+104)*X
  have err (t : ℝ) (lo : 2 ≤ t) (hi : t ≤ R+1) : |average δ F t-π*t^2| ≤ L := by
    have H := inputs m δ t mp dp d1 ww lo
    have W := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hi) (Real.sqrt_nonneg (m:ℝ))
    change _ ≤ (D+104)*X
    change √(R+1)*√(m:ℝ) ≤ 2*X at freq
    nlinarith [mul_nonneg Dpos (sub_nonneg.mpr X1)]
  obtain ⟨iw,mass,iF⟩ := base δ dp d1
  obtain ⟨low,high⟩ := bracket dp F mono R iw mass iF
  change average δ F (R-δ)-c*average δ F R ≤ (1-c)*F R at low
  change (1-c)*F R ≤ average δ F (R+δ)-c*average δ F R at high
  have E := abs_le.mp (err R (by linarith) (by linarith))
  have A := abs_le.mp (err (R-δ) (by linarith) (by linarith))
  have B := abs_le.mp (err (R+δ) (by linarith) (by linarith))
  have d2 : δ^2 ≤ X := by nlinarith [mul_nonneg dp.le (sub_nonneg.mpr d1)]
  have P : π*(R*δ) ≤ π*(2*X) := mul_le_mul_of_nonneg_left dis Real.pi_pos.le
  have Q := mul_le_mul_of_nonneg_left d2 Real.pi_pos.le
  have ck := mul_le_mul_of_nonneg_left E.1 cp
  have cl := mul_le_mul_of_nonneg_left E.2 cp
  have lp : 0 ≤ L := by dsimp [L]; positivity
  have cL := mul_le_mul_of_nonneg_right (show c ≤ 1 by linarith) lp
  have H : |(1-c)*(F R-π*R^2)| ≤ 2*L+5*π*X := by
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg Real.pi_pos.le (sq_nonneg δ)]
  rw [abs_mul,abs_of_nonneg (show 0 ≤ 1-c by linarith)] at H
  have cost := mul_le_mul_of_nonneg_right (show 1/2 ≤ 1-c by linarith) (abs_nonneg (F R-π*R^2))
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ R^(2/3:ℝ))]
  change |F R-π*R^2| ≤ _*X
  dsimp [L] at H
  nlinarith

#print axioms GaussCircleProblem.GaussianBracket.scale
#print axioms GaussCircleProblem.GaussianBracket.pointwise
end GaussCircleProblem.GaussianBracket
