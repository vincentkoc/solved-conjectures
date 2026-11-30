import Mathlib

/-! The exact change of a Jensen gap after adding the Fisher profile of
isotropic Gaussian coordinates. -/

open Set

namespace Arxiv.«2605.18081».GaussianPadding

def gap (F : ℝ → ℝ) (a b x y : ℝ) := F (a*x+b*y)-a*F x-b*F y

noncomputable def padded (F : ℝ → ℝ) (k v : ℝ) (t : ℝ) := F t+k/(v+t)

theorem gap_padded (F : ℝ → ℝ) {a b x y v : ℝ} (ha : 0≤a) (hb : 0≤b)
    (hab : a+b=1) (hx : 0 < x) (hy : 0 < y) (hv : 0 < v) (k : ℝ) :
    gap (padded F k v) a b x y = gap F a b x y -
      k*a*b*(x-y)^2 / ((v+x)*(v+y)*(v+a*x+b*y)) := by
  have g : 0 < v+a*x+b*y := by positivity
  have g' : 0 < v+(a*x+b*y) := by linarith
  have u : 0 < v+x := by positivity
  have w : 0 < v+y := by positivity
  unfold gap padded
  have e : b=1-a := by linarith
  field_simp [ne_of_gt g, ne_of_gt g', ne_of_gt u, ne_of_gt w]
  rw [e]
  ring

theorem preserves_witness (F : ℝ → ℝ) {a b x y k v : ℝ} (ha : 0≤a) (hb : 0≤b)
    (hab : a+b=1) (hx : 0 < x) (hy : 0 < y) (hv : 0 < v)
    (hg : 0 < gap F a b x y) (margin : k*a*b*(x-y)^2 < gap F a b x y*v^3) :
    ¬ ConvexOn ℝ (Ioi 0) (padded F k v) := by
  intro hc
  have h := hc.2 (show x ∈ Ioi 0 from hx) (show y ∈ Ioi 0 from hy) ha hb hab
  simp only [smul_eq_mul] at h
  have flat : gap (padded F k v) a b x y ≤ 0 := by unfold gap; linarith only [h]
  rw [gap_padded F ha hb hab hx hy hv] at flat
  have den : 0 < (v+x)*(v+y)*(v+a*x+b*y) := by positivity
  have le : v^3 ≤ (v+x)*(v+y)*(v+a*x+b*y) := by
    rw [pow_succ, pow_two]
    gcongr <;> linarith [mul_nonneg ha hx.le, mul_nonneg hb hy.le]
  have j := (le_div_iff₀ den).mp (show gap F a b x y ≤ _ by exact sub_nonpos.mp flat)
  exact (not_lt_of_ge j) (margin.trans_le (mul_le_mul_of_nonneg_left le hg.le))

#print axioms Arxiv.«2605.18081».GaussianPadding.gap_padded
#print axioms Arxiv.«2605.18081».GaussianPadding.preserves_witness

end Arxiv.«2605.18081».GaussianPadding
