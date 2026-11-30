import Green51SublinearDeletionLaw
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Scaling nested samples at a fixed macroscopic removal fraction -/

open scoped Pointwise

open Filter Topology
namespace Green51HereditaryEditRadius

noncomputable def retained (ρ : ℝ) (s : ℕ) : ℕ := ⌊(1-ρ)*s⌋₊

theorem retained_le {ρ : ℝ} (pos : 0≤ρ) (s : ℕ) : retained ρ s≤ s := by
  apply Nat.floor_le_of_le
  exact (mul_le_mul_of_nonneg_right (show 1-ρ≤1 by linarith) (show 0≤(s:ℝ) by positivity)).trans_eq (one_mul _)

theorem retained_growth (s : ℕ→ℕ) (gs : Tendsto s atTop atTop) {ρ : ℝ} (small : ρ<1) :
    Tendsto (fun i => retained ρ (s i)) atTop atTop :=
  (tendsto_nat_floor_mul_atTop (1-ρ) (sub_pos.mpr small)).comp gs

theorem retained_ratio (s : ℕ→ℕ) (gs : Tendsto s atTop atTop) {ρ : ℝ} (small : ρ≤1) :
    Tendsto (fun i => (retained ρ (s i):ℝ)/(s i:ℝ)) atTop (𝓝 (1-ρ)) :=
  (tendsto_nat_floor_mul_div_atTop (sub_nonneg.mpr small)).comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp gs)

theorem removed_ratio (s : ℕ→ℕ) (gs : Tendsto s atTop atTop) {ρ : ℝ} (pos : 0≤ρ) (small : ρ≤1) :
    Tendsto (fun i => ((s i-retained ρ (s i):ℕ):ℝ)/(s i:ℝ)) atTop (𝓝 ρ) := by
  have h := (tendsto_const_nhds (x:=(1:ℝ))).sub (retained_ratio s gs small)
  rw [show 1-(1-ρ)=ρ by ring] at h
  apply h.congr'
  filter_upwards [(tendsto_atTop.mp gs) 1] with i big
  have nz : (s i:ℝ)≠0 := by exact_mod_cast (show s i≠0 by omega)
  rw [Nat.cast_sub (retained_le pos _),sub_div,div_self nz]

theorem retained_mass (d s : ℕ→ℕ) (gs : Tendsto s atTop atTop) {lam ρ : ℝ} (small : ρ≤1)
    (mass : Tendsto (fun i => (s i:ℝ)^2/(2*(2:ℝ)^(d i))) atTop (𝓝 lam)) :
    Tendsto (fun i => (retained ρ (s i):ℝ)^2/(2*(2:ℝ)^(d i))) atTop (𝓝 (lam*(1-ρ)^2)) := by
  apply (mass.mul ((retained_ratio s gs small).pow 2)).congr'
  filter_upwards [(tendsto_atTop.mp gs) 1] with i big
  have nz : (s i:ℝ)≠0 := by exact_mod_cast (show s i≠0 by omega)
  field_simp <;> ring

theorem discarded_scale (d s : ℕ→ℕ) (gs : Tendsto s atTop atTop) {lam ρ : ℝ}
    (pos : 0≤ρ) (small : ρ≤1)
    (mass : Tendsto (fun i => (s i:ℝ)^2/(2*(2:ℝ)^(d i))) atTop (𝓝 lam)) :
    Tendsto (fun i => ((s i-retained ρ (s i):ℕ):ℝ)*s i/(2:ℝ)^(d i)) atTop (𝓝 (2*lam*ρ)) := by
  apply ((mass.const_mul 2).mul (removed_ratio s gs pos small)).congr'
  filter_upwards [(tendsto_atTop.mp gs) 1] with i big
  have nz : (s i:ℝ)≠0 := by exact_mod_cast (show s i≠0 by omega)
  field_simp <;> ring

end Green51HereditaryEditRadius

#print axioms Green51HereditaryEditRadius.retained
#print axioms Green51HereditaryEditRadius.retained_le
#print axioms Green51HereditaryEditRadius.retained_growth
#print axioms Green51HereditaryEditRadius.retained_ratio
#print axioms Green51HereditaryEditRadius.removed_ratio
#print axioms Green51HereditaryEditRadius.retained_mass
#print axioms Green51HereditaryEditRadius.discarded_scale
