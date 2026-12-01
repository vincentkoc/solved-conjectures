import Erdos66RadialMoments

/-! Real radial moments and vanishing moments at moving frequencies.
The frequency separation is measured at the cutoff scale. -/

open AdditiveCombinatorics Filter Real Erdos66AbelSquareIdentity Erdos66UniformDiscLaw
  Erdos66RadialMoments
open scoped Topology

namespace Erdos66MovingCharacters

theorem radial_norm {A : Set ℕ} {c t : ℝ} (tp : 0<t)
    (law : Tendsto (fun n : ℕ => (sumRep A n:ℝ)/log n) atTop (𝓝 c)) :
    Tendsto (fun N => ‖series A (radius t N:ℂ)‖/sqrt (scale N)) atTop (𝓝 (sqrt (|c|/t))) := by
  have inside := radial_inside tp (w:=fun _ => (1:ℂ)) (fun _ => norm_one)
  simp only [mul_one] at inside
  have d := modulus law (by positivity : 0<1/t+1) inside
  have g := (radial_geometry tp).const_mul |c|
  have s : Tendsto (fun N => (‖series A (radius t N:ℂ)‖/sqrt (scale N))^2) atTop (𝓝 (|c|/t)) := by
    apply (show Tendsto _ _ (𝓝 (|c|/t)) from (show (0:ℝ)+|c| * (1/t)=|c|/t by ring) ▸ d.add g).congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with N np
    have pos := sub_pos.mpr (radius_bounds tp np).2.1
    rw [←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos]
    ring
  exact s.sqrt.congr (fun N => sqrt_sq (div_nonneg (norm_nonneg _) (sqrt_nonneg _)))

theorem separation {w : ℕ → ℂ} (unit : ∀ N, ‖w N‖=1) {t : ℝ} (tp : 0<t)
    (far : Tendsto (fun N : ℕ => (N:ℝ)*‖1-w N‖) atTop atTop) :
    Tendsto (fun N : ℕ => (N:ℝ)*‖1-(radius t N:ℂ)*w N‖) atTop atTop := by
  have shifted : Tendsto (fun N : ℕ => (N:ℝ)*‖1-w N‖-t) atTop atTop :=
    tendsto_atTop.mpr (fun a => (far.eventually_ge_atTop (a+t)).mono (fun n h => by linarith))
  apply tendsto_atTop_mono' _ _ shifted
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N np
  have nr : (0:ℝ)<N := by exact_mod_cast np
  have rlt := (radius_bounds tp np).2.1
  have e : 1-radius t N≤t/N := by
    dsimp [radius]
    rw [neg_div]
    linarith only [add_one_le_exp (-(t/(N:ℝ)))]
  have changeRoot : ‖((radius t N:ℂ)-1)*w N‖=1-radius t N := by
    rw [norm_mul,unit,mul_one,←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,
      Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr rlt.le)]
    ring
  have tri : ‖1-w N‖≤‖1-(radius t N:ℂ)*w N‖+(1-radius t N) := by
    rw [←changeRoot]
    calc
      _ = ‖(1-(radius t N:ℂ)*w N)+((radius t N:ℂ)-1)*w N‖ := congrArg norm (by ring)
      _ ≤ _ := norm_add_le _ _
  have b := (le_div_iff₀ nr).mp e
  nlinarith only [mul_le_mul_of_nonneg_left tri nr.le,b]

theorem minor {A : Set ℕ} {c t : ℝ} (tp : 0<t)
    (law : Tendsto (fun n : ℕ => (sumRep A n:ℝ)/log n) atTop (𝓝 c))
    {w : ℕ → ℂ} (unit : ∀ N, ‖w N‖=1)
    (far : Tendsto (fun N : ℕ => (N:ℝ)*‖1-w N‖) atTop atTop) :
    Tendsto (fun N => series A ((radius t N:ℂ)*w N)/(sqrt (scale N):ℝ)) atTop (𝓝 0) := by
  have d := modulus law (by positivity : 0<1/t+1) (radial_inside tp unit)
  have inv := tendsto_const_nhds (x:=|c|) |>.div_atTop (separation unit tp far)
  have sum := d.add inv
  rw [add_zero] at sum
  have s : Tendsto (fun N => (‖series A ((radius t N:ℂ)*w N)‖/sqrt (scale N))^2) atTop (𝓝 0) :=
    sum.congr (fun _ => by ring)
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have root := s.sqrt
  rw [sqrt_zero] at root
  apply root.congr
  intro N
  rw [sqrt_sq (div_nonneg (norm_nonneg _) (sqrt_nonneg _)),norm_div,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]

end Erdos66MovingCharacters
