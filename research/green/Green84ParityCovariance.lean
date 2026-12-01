import Mathlib

/-! A normalized fourth-moment defect controls a family of real correlation tests. -/

open MeasureTheory

namespace Green84ParityCovariance

noncomputable def mean (f : ℝ → ℝ) : ℝ := ∫ x in (0:ℝ)..1,f x

theorem mean_add (f g : ℝ → ℝ) (cf : Continuous f) (cg : Continuous g) :
    mean (fun x => f x+g x)=mean f+mean g :=
  intervalIntegral.integral_add (cf.intervalIntegrable _ _) (cg.intervalIntegrable _ _)

theorem mean_sub (f g : ℝ → ℝ) (cf : Continuous f) (cg : Continuous g) :
    mean (fun x => f x-g x)=mean f-mean g :=
  intervalIntegral.integral_sub (cf.intervalIntegrable _ _) (cg.intervalIntegrable _ _)

theorem mean_mul (a : ℝ) (f : ℝ → ℝ) : mean (fun x => a*f x)=a*mean f :=
  intervalIntegral.integral_const_mul _ _

theorem mean_const (a : ℝ) : mean (fun _ => a)=a := by simp [mean,intervalIntegral.integral_const]

theorem mean_mono {f g : ℝ → ℝ} (cf : Continuous f) (cg : Continuous g) (le : ∀ x,f x≤g x) :
    mean f ≤ mean g := intervalIntegral.integral_mono_on (by norm_num) (cf.intervalIntegrable _ _)
      (cg.intervalIntegrable _ _) (fun x _ => le x)

theorem cauchy (f g : ℝ → ℝ) (cf : Continuous f) (cg : Continuous g) :
    (mean (fun x => f x*g x))^2 ≤ mean (fun x => (f x)^2)*mean (fun x => (g x)^2) := by
  have quad (t : ℝ) : 0 ≤ mean (fun x => (g x)^2)*(t*t) + (2*mean (fun x => f x*g x))*t+
      mean (fun x => (f x)^2) := by
    have h := mean_mono (f:=fun _ => 0) continuous_const
      (g:=fun x => (t*g x+f x)^2) (by fun_prop) (fun x => sq_nonneg _)
    rw [mean_const] at h
    have eq : (fun x => (t*g x+f x)^2) =
        fun x => ((t*t)*(g x)^2+(2*t)*(f x*g x))+(f x)^2 := funext (fun _ => by ring)
    rw [eq,mean_add _ _ (by fun_prop) (by fun_prop),mean_add _ _ (by fun_prop) (by fun_prop),
      mean_mul,mean_mul] at h
    linarith only [h]
  have h := discrim_le_zero quad
  dsimp [discrim] at h
  nlinarith only [h]

theorem variance (f : ℝ → ℝ) (cf : Continuous f) :
    mean (fun x => (f x-mean f)^2)=mean (fun x => (f x)^2)-(mean f)^2 := by
  have eq : (fun x => (f x-mean f)^2)=fun x => ((f x)^2-(2*mean f)*f x)+(mean f)^2 :=
    funext fun _ => by ring
  rw [eq,mean_add _ _ (by fun_prop) continuous_const,mean_sub _ _ (by fun_prop) (by fun_prop),mean_mul,mean_const]
  ring

theorem estimate (v w : ℝ → ℝ) (cv : Continuous v) (cw : Continuous w) :
    mean (fun x => w x*v x) ≤ mean w*mean v+Real.sqrt
      ((mean (fun x => (w x)^2)-(mean w)^2)*(mean (fun x => (v x)^2)-(mean v)^2)) := by
  have h := cauchy (fun x => w x-mean w) (fun x => v x-mean v) (cw.sub continuous_const) (cv.sub continuous_const)
  rw [variance _ cw,variance _ cv] at h
  have eq : (fun x => (w x-mean w)*(v x-mean v))=
    fun x => ((w x*v x-mean v*w x)-(mean w)*v x)+mean w*mean v := funext fun _ => by ring
  rw [eq,mean_add _ _ (by fun_prop) continuous_const,mean_sub _ _ (by fun_prop) (by fun_prop),
    mean_sub _ _ (by fun_prop) (by fun_prop),mean_mul,mean_mul,mean_const] at h
  have a := Real.le_sqrt_of_sq_le h
  linarith only [a]

end Green84ParityCovariance
