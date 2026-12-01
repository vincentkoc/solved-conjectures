import Erdos66UniformDiscLaw

/-! At each positive radial parameter, the normalized mass converges
to the positive square root of the limiting squared series. -/

open AdditiveCombinatorics Filter Real Erdos66AbelSquareIdentity Erdos66UniformDiscLaw
open scoped Topology

namespace Erdos66RadialMoments

noncomputable def radius (t : ℝ) (N : ℕ) := exp (-t/N)

theorem radius_bounds {t : ℝ} (tp : 0<t) {N : ℕ} (np : 0<N) :
    0<radius t N ∧ radius t N<1 ∧
    (N:ℝ)/t ≤ (1-radius t N)⁻¹ ∧ (1-radius t N)⁻¹ ≤ (N:ℝ)/t+1 := by
  have np' : (0:ℝ)<N := by exact_mod_cast np
  have q := div_pos tp np'
  have negative : -t/(N:ℝ)=-(t/N) := neg_div _ _
  have pos : 0<radius t N := exp_pos _
  have lt : radius t N<1 := exp_lt_one_iff.mpr (by rw [negative];exact neg_neg_of_pos q)
  have dp := sub_pos.mpr lt
  have e1 := add_one_le_exp (-t/(N:ℝ))
  have e2 := add_one_le_exp (t/(N:ℝ))
  have prod : exp (t/N)*radius t N=1 := by rw [radius,←exp_add];ring_nf;simp
  have upper : (1+(t/N))*(radius t N)≤1 := by
    calc
      _ ≤ exp (t/N)*radius t N := by rw [add_comm (1:ℝ)];exact mul_le_mul_of_nonneg_right e2 pos.le
      _ = _ := prod
  refine ⟨pos,lt,?_,?_⟩
  · rw [←one_div,le_div_iff₀ dp]
    have small : 1-radius t N≤t/N := by dsimp [radius];linarith
    have e := mul_le_mul_of_nonneg_left small (div_nonneg np'.le tp.le)
    calc
      _ ≤ ((N:ℝ)/t)*(t/N) := e
      _ = _ := by field_simp
  · rw [←one_div,div_le_iff₀ dp]
    have e : (radius t N)*(N+t)≤N := by
      have s := mul_le_mul_of_nonneg_right upper np'.le
      field_simp at s
      nlinarith only [s]
    apply (mul_le_mul_iff_left₀ tp).mp
    field_simp
    nlinarith only [e]

theorem radial_geometry {t : ℝ} (tp : 0<t) :
    Tendsto (fun N : ℕ => (1-radius t N)⁻¹/(N:ℝ)) atTop (𝓝 (1/t)) := by
  have inv : Tendsto (fun N : ℕ => 1/(N:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_nhds (x:=1/t)) (show Tendsto (fun N : ℕ => 1/t+1/N) atTop (𝓝 (1/t)) by simpa using (tendsto_const_nhds (x:=1/t)).add inv)
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with N np
    have np' : (0:ℝ)<N := by exact_mod_cast np
    rw [le_div_iff₀ np']
    calc
      _ = (N:ℝ)/t := by ring
      _ ≤ _ := (radius_bounds tp np).2.2.1
  · filter_upwards [eventually_ge_atTop (1:ℕ)] with N np
    have np' : (0:ℝ)<N := by exact_mod_cast np
    rw [div_le_iff₀ np']
    calc
      _ ≤ (N:ℝ)/t+1 := (radius_bounds tp np).2.2.2
      _ = _ := by field_simp

theorem radial_inside {t : ℝ} (tp : 0<t) {w : ℕ → ℂ} (unit : ∀ N, ‖w N‖=1) :
    ∀ᶠ N : ℕ in atTop, ‖(radius t N:ℂ)*w N‖<1 ∧ (1-‖(radius t N:ℂ)*w N‖)⁻¹≤(1/t+1)*N := by
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N np
  obtain ⟨pos,lt,_,bound⟩ := radius_bounds tp np
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos,unit,mul_one]
  constructor
  · exact lt
  · apply bound.trans
    have nr : (1:ℝ)≤N := by exact_mod_cast np
    calc
      _ ≤ (N:ℝ)/t+N := add_le_add_right nr _
      _ = _ := by ring

end Erdos66RadialMoments
