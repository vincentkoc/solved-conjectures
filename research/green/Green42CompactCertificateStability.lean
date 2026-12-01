import Green42AffineKernelChart
import Green42RadialFourierSampling

/-! Sharp first-order upper estimate for every compactly supported one-dimensional
Cohn–Elkies witness, in the host's minimum-distance-two normalization. -/

open Green42AffineKernelChart Green42RealRadialTransform Green42ContinuousTentEstimate
open Green42RadialFourierSampling Green42FiniteToeplitzCertificate
open MeasureTheory

namespace Green42CompactCertificateStability

noncomputable def deficit (f : Line → ℝ) : ℝ := 1-Green42.fHat f 0/(2*f 0)

theorem bound {f : Line → ℝ} (hyp : Green42.SatisfiesCohnElkiesScheme f)
    (support : ∀ x, 2 ≤ ‖x‖ → f x=0) :
    0 ≤ deficit f ∧ deficit f < 1 ∧ ∀ x,
      |f x/f 0-max 0 (1-‖x‖/2)| ≤ Real.sqrt ((1-deficit f)*deficit f)/2+2*deficit f := by
  obtain ⟨cf,even,fi,fI,freq⟩ := inputs hyp
  have h0 := hyp.2.2.2.2.2
  have hp := hyp.2.2.2.2.1
  let g (x : ℝ) := pull f x/f 0
  have sg (x : ℝ) (hx : 2 ≤ |x|) : pull f x=0 := support _ (by simpa [Real.norm_eq_abs] using hx)
  have cg : Continuous g := cf.div_const _
  have eg : g.Even := fun x => by dsimp [g]; rw [even x]
  have pg : positiveSamples g := by
    intro N hn L
    have h := (positive _ cf even fi fI freq N hn L).smul (inv_nonneg.mpr h0.le)
    convert h using 1
    ext i j
    simp [matrix,g,div_eq_inv_mul,smul_eq_mul]
  have base := uniform g cg (by simp [g,pull,h0.ne']) eg
    (fun x hx => by simp [g,sg x hx]) pg
  have eq : (∫ x in (0:ℝ)..2,g x)=1-deficit f := by
    rw [show (∫ x in (0:ℝ)..2,g x)=(∫ x in (0:ℝ)..2,pull f x)/f 0 from
      intervalIntegral.integral_div _ _,half_integral _ cf even sg,density_chart]
    simp only [map_zero,deficit]
    ring
  dsimp only at base
  rw [eq] at base
  obtain ⟨q0,q1,h⟩ := base
  have hd : deficit f < 1 := by
    dsimp [deficit]
    have hratio : 0<Green42.fHat f 0/(2*f 0) := by positivity
    linarith
  refine ⟨by linarith,hd,?_⟩
  intro x
  obtain ⟨t,rfl⟩ := chart.surjective x
  simpa only [g,pull,tent,chart.norm_map,Real.norm_eq_abs,sub_sub_cancel] using h t

theorem equality {f : Line → ℝ} (hyp : Green42.SatisfiesCohnElkiesScheme f)
    (support : ∀ x, 2 ≤ ‖x‖ → f x=0) (opt : f 0/Green42.fHat f 0=1/2) :
    ∀ x, f x=f 0*max 0 (1-‖x‖/2) := by
  have a := hyp.2.2.2.2.2
  have b := hyp.2.2.2.2.1
  have h : deficit f=0 := by
    have q := (div_eq_iff b.ne').1 opt
    unfold deficit
    rw [show Green42.fHat f 0=2*f 0 by linarith,div_self (by positivity)]
    norm_num
  intro x
  have r := (bound hyp support).2.2 x
  rw [h] at r
  have e : f x/f 0=max 0 (1-‖x‖/2) := by
    apply sub_eq_zero.mp
    apply abs_eq_zero.mp
    exact le_antisymm (by simpa using r) (abs_nonneg _)
  rw [(div_eq_iff a.ne').mp e,mul_comm]

end Green42CompactCertificateStability
