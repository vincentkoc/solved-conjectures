import Green42RealRadialTransform

/-! The half-width hat and the Fourier dilation in the real-line normalization. -/

open Green42RealRadialTransform MeasureTheory
open scoped FourierTransform

namespace Green42DilationOfHat

noncomputable def hat (x : ℝ) : ℝ := max 0 (1-2*|x|)

theorem hat_continuous : Continuous hat := by unfold hat; fun_prop

theorem hat_even : hat.Even := fun x => by simp [hat]

theorem hat_bound (x : ℝ) : |hat x| ≤ 1 := by
  rw [hat,abs_of_nonneg (le_max_left _ _),max_le_iff]
  exact ⟨zero_le_one,by linarith [abs_nonneg x]⟩

theorem hat_vanish {x : ℝ} (h : 1/2 ≤ |x|) : hat x=0 := by
  exact max_eq_left (by linarith)

theorem hat_integrable : Integrable hat := by
  apply hat_continuous.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (K:=Set.Icc (-1:ℝ) 1) isCompact_Icc
  intro x hx
  apply hat_vanish
  contrapose! hx
  exact ⟨by linarith [neg_abs_le x],by linarith [le_abs_self x]⟩

theorem fourier_dilation (g : ℝ → ℝ) (w : ℝ) :
    𝓕 (complexify (fun x => g (4*x)/2)) w = (1/8:ℂ)*𝓕 (complexify g) (w/4) := by
  rw [transform,transform]
  let F (x : ℝ) := phase (w/4) (-x)*(g x:ℂ)
  have id (x : ℝ) : phase w (-x)=phase (w/4) (-(4*x)) := by
    unfold phase
    congr 2
    ring
  calc _ = (1/2:ℂ)*∫ x : ℝ, F (4*x) := by
              rw [← integral_const_mul]
              apply integral_congr_ae
              filter_upwards with x
              dsimp [F]
              rw [id]
              push_cast
              ring
       _ = _ := by
              rw [Measure.integral_comp_mul_left F 4,Complex.real_smul]
              norm_num
              dsimp [F]
              ring

end Green42DilationOfHat
