import ThetaFullCotangentMesh
import ThetaCenteredHarmonicNumbers

/-! Whole positive-integer cotangent grid before applying parity decomposition. -/
namespace Arxiv.«2501.03234».ThetaFullCotangentRow
open Finset Set Real ThetaFullCotangentMesh ThetaRegularCotangentMesh
noncomputable section

def sampled (m : ℕ) (y : ℝ) := ∑ k∈range m,cos (((k:ℝ)+1)*y)/sin (((k:ℝ)+1)*y)

theorem scaled : ∃ B : ℝ,0<B ∧ ∀ (m : ℕ) (y : ℝ),0<y → y≤π/4 →
    |((m:ℝ)+1/2)*y-π/2|≤y/2 →
    |y*sampled m y-(eulerMascheroniConstant-log y)|≤B*y^2 := by
  obtain ⟨A,hA,H⟩ := translated
  refine ⟨A+6,by positivity,?_⟩
  intro m y hy hsmall hgap
  let t := ((m:ℝ)+1/2)*y
  have hlow : π/4≤t := by dsimp [t];linarith only [(abs_le.mp hgap).1,hsmall,pi_pos]
  have hhigh : t≤3*π/4 := by dsimp [t];linarith only [(abs_le.mp hgap).2,hsmall,pi_pos]
  have ht : 0<t := by dsimp [t];positivity
  have hs : 0<sin t := sin_pos_of_pos_of_lt_pi ht (by linarith only [hhigh,pi_pos])
  have hquad := H m y hy hhigh
  have hh := ThetaCenteredHarmonicNumbers.original m
  have hlog := endpoint (show 0≤y/2 by positivity) (by linarith only [hsmall,hy] : y/2≤π/4) hgap
  have h0 := origin (show 0<y/2 by positivity) (by linarith only [hsmall,hy] : y/2≤π/4)
  have hsq : 1/((m:ℝ)+1)^2≤4*y^2 := by
    have h₁ : 1≤2*((m:ℝ)+1)*y := by dsimp only [t] at hlow;linarith only [hlow,pi_gt_three,hy]
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [mul_self_le_mul_self (show (0:ℝ)≤1 by norm_num) h₁]
  have hH := hh.trans hsq
  have hsum : y*sampled m y=y*(∑ k∈range m,g (((k:ℝ)+1)*y))+(harmonic m:ℝ) := by
    unfold sampled harmonic;push_cast
    rw [mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl;intro k _
    dsimp only [g];field_simp <;> ring
  have he : F t=log (sin t)-log ((m:ℝ)+1/2)-log y := by
    rw [F,sinc_of_ne_zero ht.ne',log_div hs.ne' ht.ne']
    dsimp only [t];rw [log_mul (by positivity) hy.ne'];ring
  have h0' := h0
  rw [←abs_neg (F (y/2))] at h0'
  have hz := (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans (add_le_add
    ((abs_add_le ..).trans (add_le_add hquad hH)) hlog)) h0')
  change |y*∑ k∈range m,g (((k:ℝ)+1)*y)-(F t-F (y/2))+
      (ThetaCenteredHarmonicNumbers.difference m-eulerMascheroniConstant)+log (sin t)+ -F (y/2)|
      ≤A*y^2+4*y^2+(y/2)^2+(y/2)^2 at hz
  rw [he,ThetaCenteredHarmonicNumbers.difference] at hz
  rw [hsum]
  apply le_trans _ (hz.trans (by nlinarith only [sq_nonneg y] : _≤(A+6)*y^2))
  apply le_of_eq;congr 1;ring

#print axioms scaled
end
end Arxiv.«2501.03234».ThetaFullCotangentRow
