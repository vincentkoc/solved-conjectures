import ThetaRegularCotangentMesh
import ThetaOddHarmonicQuadrature

/-! Endpoint cancellation for the entire cotangent row. -/
namespace Arxiv.«2501.03234».ThetaWholeCotangentRow
open Filter Finset Set Real ThetaDivisibleDiagonal ThetaRegularCotangentMesh
noncomputable section

def sampled (m : ℕ) (y : ℝ) := ∑ k∈range m,cos ((2*(k:ℝ)+1)*y)/sin ((2*(k:ℝ)+1)*y)

theorem scaled : ∃ B : ℝ,0<B ∧ ∀ (m : ℕ) (y : ℝ),0< m → 0<y → y≤π/4 →
    |2*(m:ℝ)*y-π/2|≤y →
    |2*y*sampled m y-(eulerMascheroniConstant+log 2-log y)|≤B*y^2 := by
  obtain ⟨A,hA,H⟩ := mesh
  refine ⟨A+3,by positivity,?_⟩
  intro m y hm hy hsmall hgap
  let t := 2*(m:ℝ)*y
  have hlow : π/4≤t := by dsimp [t];linarith only [(abs_le.mp hgap).1,hsmall]
  have hhigh : t≤3*π/4 := by dsimp [t];linarith only [(abs_le.mp hgap).2,hsmall]
  have ht : 0<t := by dsimp [t];positivity
  have hs : 0<sin t := sin_pos_of_pos_of_lt_pi ht (by linarith only [hhigh,pi_pos])
  have hquad := H m y hy hhigh
  have hh := ThetaOddHarmonicQuadrature.original hm
  have hlog := endpoint hy.le hsmall hgap
  have hsq : 1/(16*(m:ℝ)^2)≤y^2 := by
    have h₁ : 1≤4*(m:ℝ)*y := by dsimp only [t] at hlow;linarith only [hlow,pi_gt_three]
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [mul_self_le_mul_self (show (0:ℝ)≤1 by norm_num) h₁]
  have hH := mul_le_mul_of_nonneg_left (hh.trans hsq) (show 0≤(2:ℝ) by norm_num)
  have hHO : |2*(ThetaDiagonalHarmonicRate.remainder m-(eulerMascheroniConstant+log 2)/2)|≤2*y^2 := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact hH
  have hsum : 2*y*sampled m y=2*y*(∑ k∈range m,g ((2*(k:ℝ)+1)*y))+2*oddHarmonic m := by
    rw [sampled,oddHarmonic,mul_sum,mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl;intro k _
    dsimp [g];field_simp <;> ring
  have he : F t=log (sin t)-log (2*(m:ℝ))-log y := by
    rw [F,sinc_of_ne_zero ht.ne',log_div hs.ne' ht.ne']
    dsimp only [t]
    rw [log_mul (by positivity) hy.ne'];ring
  have hz := (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add hquad hHO)) hlog)
  change |2*y*∑ k∈range m,g ((2*(k:ℝ)+1)*y)-F t+
      2*(ThetaDiagonalHarmonicRate.remainder m-(eulerMascheroniConstant+log 2)/2)+log (sin t)|
      ≤A*y^2+2*y^2+y^2 at hz
  rw [he,ThetaDiagonalHarmonicRate.remainder] at hz
  rw [hsum]
  convert hz using 1 <;> first | congr 1;ring | ring

#print axioms scaled
end
end Arxiv.«2501.03234».ThetaWholeCotangentRow
