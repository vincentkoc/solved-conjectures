import Green84WindowOrthogonality
import Green84OddSineWindow

/-! Evaluation of the sine-window mass for a single frequency and for the
first consecutive odd frequencies. -/

open Finset MeasureTheory Real Green84WindowOrthogonality Green84OddSineWindow
open Green84UnitCharacters Green84ParityCovariance

namespace Green84HarmonicLagWindows

def mode (j : ℕ) := 2*j+1

theorem injective_mode : Function.Injective mode := by
  intro i j h
  unfold mode at h
  omega

def window (m : ℕ) := (range m).image mode

theorem odd_window (m d : ℕ) (h : d ∈ window m) : Odd d := by
  obtain ⟨j, _, rfl⟩ := mem_image.mp h
  exact ⟨j,rfl⟩

theorem sum_window {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → M) :
    ∑ d ∈ window m,f d=∑ j ∈ range m,f (mode j) := sum_image (fun _ _ _ _ h => injective_mode h)

theorem sine_window (m : ℕ) (x : ℝ) :
    sine (window m) (fun _ => 1) x=trig m (2*π*x) := by
  rw [sine_sum,sum_window]
  unfold trig
  refine sum_congr rfl ?_
  intro j _
  rw [one_mul,wave_im]
  congr 1
  unfold mode
  push_cast
  ring

theorem harmonic_mass (m : ℕ) :
    mean (fun x => |sine (window m) (fun _ => 1) x|)=
      (2/π)*∑ j ∈ range m,1/(2*(j:ℝ)+1) := by
  simp only [sine_window,mean,absolute_mean]

theorem single_mass {d : ℕ} (hd : 0 < d) :
    mean (fun x => |sine {d} (fun _ => 1) x|)=2/π := by
  let F (x : ℝ) := |Real.sin (2*π*x)|
  have cf : Continuous F := by dsimp [F]; fun_prop
  have per : Function.Periodic F 1 := by
    intro x
    simp only [F,show 2*π*(x+1)=2*π*x+2*π by ring,Real.sin_add_two_pi]
  have base : (∫ x in (0:ℝ)..1,F x)=2/π := by
    simpa [F,trig] using absolute_mean 1
  have runs := per.intervalIntegral_add_zsmul_eq (d:ℤ) 0 (fun x y => cf.intervalIntegrable x y)
  have runs' : (∫ x in (0:ℝ)..(d:ℝ),F x)=(d:ℝ)*(2/π) := by
    simpa [zsmul_eq_mul,base] using runs
  have h : (d:ℝ) ≠ 0 := by positivity
  have eq (x : ℝ) : |sine {d} (fun _ => 1) x|=F ((d:ℝ)*x) := by
    simp only [sine_sum,sum_singleton,one_mul,wave_im,Int.cast_natCast,F]
    congr 2
    ring
  simp only [eq,mean]
  rw [intervalIntegral.integral_comp_mul_left F h,mul_zero,mul_one,runs']
  simp [smul_eq_mul,h]

end Green84HarmonicLagWindows
