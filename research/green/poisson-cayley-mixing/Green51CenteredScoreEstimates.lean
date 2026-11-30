import Green51SliceScoreTails

/-! # An exponential bound at a fixed fraction of the cube size -/

open scoped Pointwise

open Finset Real Green53BasisHoles
namespace Green51PoissonCayleyMixing
open scoped Classical Pointwise
local notation "Ω" => Green51UniformSliceSpectrum.slice

theorem critical_score {n s : ℕ} (r : s≤2^n) (sp : 0< s) (w : Cube n→ℝ) (v : ℕ→ℝ)
    (ww : ∀ a,|w a|≤1) (vv : ∀ j,0≤v j ∧ v j≤1) {δ η K : ℝ} (dp : 0<δ) (hp : 0<η)
    (cap : η≤1) (small : 4*η*K≤δ) (budget : (s:ℝ)^2≤K*(2:ℝ)^n) :
    ((score_bad s w v (δ*(2:ℝ)^n)).card:ℝ)/((2^n).choose s:ℝ)≤
      2*exp (-(η*δ/4)*((2:ℝ)^n/s)) := by
  let N := (2:ℝ)^n
  have spos : (0:ℝ)< s := by exact_mod_cast sp
  have npos : 0<N := by dsimp [N];positivity
  have twop : (2:ℝ)*s≠0 := by positivity
  have cancel : (η/(2*s))*(2*s)=η := div_mul_cancel₀ _ twop
  have tail := score_tail (n:=n) (s:=s) (by simpa [Cube] using r) w v ww vv
    (t:=η/(2*s)) (τ:=δ*N) (by positivity) (by rwa [cancel])
  rw [cancel] at tail
  simp only [Green51UniformSliceSpectrum.slice_card,Cube,Fintype.card_fun,ZMod.card,Fintype.card_fin] at tail
  apply tail.trans
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by norm_num)
  change (s:ℝ)*η^2-(η/(2*s))*(δ*N)≤-(η*δ/4)*(N/s)
  field_simp [ne_of_gt spos]
  change (s:ℝ)^2≤K*N at budget
  nlinarith only [mul_le_mul_of_nonneg_right budget hp.le,mul_le_mul_of_nonneg_right small npos.le]

end Green51PoissonCayleyMixing

#print axioms Green51PoissonCayleyMixing.critical_score
