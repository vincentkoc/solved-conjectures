import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! A cubic local midpoint error, including the removable endpoint of log(sinc). -/
namespace Arxiv.«2501.03234».ThetaCenteredQuadrature
open Real Set Filter
noncomputable section

theorem smooth_sinc (n : ℕ) : ContDiff ℝ n Real.sinc := by
  have hd : Differentiable ℂ (dslope Complex.sin 0) :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope (s:=univ) univ_mem).2
      Complex.differentiable_sin.differentiableOn)
  have he : (fun x : ℝ => (dslope Complex.sin 0 (x:ℂ)).re) = Real.sinc := by
    funext x
    by_cases hx : x=0
    · subst x;simp [dslope_same,Complex.deriv_sin]
    · have hx' : (x:ℂ)≠0 := by exact_mod_cast hx
      rw [dslope_of_ne _ hx',slope_def_field,sinc_of_ne_zero hx]
      simp [←Complex.ofReal_sin,←Complex.ofReal_div]
  exact he ▸ (hd.contDiff.real_of_complex)

theorem regularity {x : ℝ} (hx : x∈Icc 0 (3*π/4)) :
    ContDiffAt ℝ 3 (fun z : ℝ => log (sinc z)) x := by
  apply (smooth_sinc 3).contDiffAt.log
  rcases eq_or_lt_of_le hx.1 with h|h
  · simp [←h]
  · rw [sinc_of_ne_zero h.ne']
    exact (div_pos (sin_pos_of_pos_of_lt_pi h (by linarith [hx.2,pi_pos])) h).ne'

private theorem endpoint {f : ℝ → ℝ} {lo hi b x C : ℝ}
    (hf : ∀ t∈Icc lo hi,ContDiffAt ℝ 3 f t)
    (hC : ∀ t∈Icc lo hi,|iteratedDeriv 3 f t|≤C)
    (hb : b∈Icc lo hi) (hx : x∈Icc lo hi) (hne : b≠x) :
    |f x-(f b+(x-b)*deriv f b+(x-b)^2/2*iteratedDeriv 2 f b)|≤C*|x-b|^3/6 := by
  have hs := uIcc_subset_Icc hb hx
  have hF : ContDiffOn ℝ (2+1) f (uIcc b x) := fun t ht => (hf t (hs ht)).contDiffWithinAt
  obtain ⟨t,ht,he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n:=2) hne hF
  have h₁ := iteratedDerivWithin_eq_iteratedDeriv (n:=1) (uniqueDiffOn_uIcc hne)
    ((hf b hb).of_le (by norm_num)) (left_mem_uIcc)
  have h₂ := iteratedDerivWithin_eq_iteratedDeriv (n:=2) (uniqueDiffOn_uIcc hne)
    ((hf b hb).of_le (by norm_num)) (left_mem_uIcc)
  have hp : taylorWithinEval f 2 (uIcc b x) b x =
      f b+(x-b)*deriv f b+(x-b)^2/2*iteratedDeriv 2 f b := by
    rw [taylorWithinEval_succ f 1,taylorWithinEval_succ f 0]
    norm_num [h₁,h₂,iteratedDeriv_one] <;> ring_nf <;> simp
  rw [←hp,he,abs_div,abs_mul,abs_pow]
  norm_num
  gcongr
  exact hC t (hs ⟨ht.1.le,ht.2.le⟩)

theorem midpoint {f : ℝ → ℝ} {lo hi b y C : ℝ} (hy : 0<y)
    (hf : ∀ t∈Icc lo hi,ContDiffAt ℝ 3 f t)
    (hC : ∀ t∈Icc lo hi,|iteratedDeriv 3 f t|≤C)
    (hl : lo≤b-y) (hr : b+y≤hi) :
    |f (b+y)-f (b-y)-2*y*deriv f b|≤C*y^3/3 := by
  have hb : b∈Icc lo hi := ⟨by linarith,by linarith⟩
  have hp := endpoint hf hC hb (x:=b+y) ⟨by linarith,hr⟩ (by linarith)
  have hm := endpoint hf hC hb (x:=b-y) ⟨hl,by linarith⟩ (by linarith)
  have h := (abs_sub _ _).trans (add_le_add hp hm)
  rw [show b+y-b=y by ring,show b-y-b= -y by ring,abs_neg,abs_of_pos hy] at h
  convert h using 1 <;> congr 1 <;> ring

#print axioms smooth_sinc
#print axioms midpoint

end
end Arxiv.«2501.03234».ThetaCenteredQuadrature
