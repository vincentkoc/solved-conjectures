import ThetaWholeCotangentRow
import ThetaDiagonalSingleRow

/-! Uniform second-order approximation of each divisible diagonal row. -/
namespace Arxiv.«2501.03234».ThetaDiagonalRowCancellation
open Finset Real ThetaReciprocalCutoff ThetaCotangentTriangle ThetaDivisibleDiagonal ThetaDiagonalFiniteModel
noncomputable section

def V (p u : ℕ) := ∑ k∈range (multiplierCount p u),weight p (u*(2*k+1))

theorem scaled_identity (p u : ℕ) : V p u=ThetaWholeCotangentRow.sampled (multiplierCount p u) (π*u/(2*(p:ℝ))) := by
  apply sum_congr rfl;intro k _
  change (tan (π*((u*(2*k+1):ℕ):ℝ)/(2*p)))⁻¹ = _
  rw [tan_eq_sin_div_cos,inv_div]
  push_cast
  congr 2 <;> ring

theorem uniform : ∃ C : ℝ,0<C ∧ ∀ p u : ℕ,0<u → u<p →
    |weight p u*V p u-(linearWeight p u)^2*main p u|≤
      C+oddHarmonic (multiplierCount p u) := by
  obtain ⟨B,hB,H⟩ := ThetaWholeCotangentRow.scaled
  let A := 8+4*|c|
  have hA : 0<A := by dsimp [A];positivity
  refine ⟨B+A,by positivity,?_⟩
  intro p u hu hup
  have hp' : 0<(p:ℝ) := by exact_mod_cast hu.trans hup
  have hu' : 0<(u:ℝ) := by exact_mod_cast hu
  let y := π*u/(2*(p:ℝ))
  let m := multiplierCount p u
  have hy : 0<y := by dsimp [y];positivity
  have hW : linearWeight p u=y⁻¹ := by dsimp [linearWeight,y];rw [inv_div]
  have hm₀ : 0≤oddHarmonic m := sum_nonneg (fun k _ => by positivity)
  by_cases hs : 2*u≤p
  · obtain ⟨hm,hl,hh,_⟩ := ThetaMultipleHarmonicError.spacing hu hup
    have hlow : (p:ℝ)≤(2*(m:ℝ)+1)*u := by exact_mod_cast hl
    have hhigh : 2*(m:ℝ)*u≤p+u := by exact_mod_cast hh
    have hyπ : y≤π/4 := by
      dsimp [y];rw [div_le_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left (show 2*(u:ℝ)≤p by exact_mod_cast hs) pi_pos.le]
    have hgap : |2*(m:ℝ)*y-π/2|≤y := by
      rw [abs_le];dsimp [y];constructor <;> field_simp
      · nlinarith only [hlow]
      · nlinarith only [hhigh]
    have he := H m y hm hy hyπ hgap
    have hid := scaled_identity p u
    change V p u=ThetaWholeCotangentRow.sampled m y at hid
    rw [←hid] at he
    have hc : eulerMascheroniConstant+log 2-log y=2*main p u := by
      dsimp [main,c,y]
      rw [log_div (by positivity) (by positivity),log_mul pi_pos.ne' hu'.ne',
        log_mul (by norm_num) hp'.ne',log_div (by norm_num) pi_pos.ne'];ring
    rw [hc] at he
    have hi : |linearWeight p u*V p u-(linearWeight p u)^2*main p u|≤B/2 := by
      rw [hW]
      apply (mul_le_mul_iff_right₀ (show 0<2*y^2 by positivity)).mp
      rw [←abs_of_pos (show 0<2*y^2 by positivity),←abs_mul]
      rw [show 2*y^2*(y⁻¹*V p u-y⁻¹^2*main p u)=2*y*V p u-2*main p u by field_simp]
      simp only [abs_of_pos (show 0<2*y^2 by positivity)]
      nlinarith only [he,sq_nonneg y]
    have ho := ThetaDiagonalOuterRate.row hu hup
    change |(weight p u-linearWeight p u)*V p u|≤oddHarmonic m at ho
    have h := (abs_add_le ..).trans (add_le_add ho hi)
    change |weight p u*V p u-(linearWeight p u)^2*main p u|≤_
    calc
      _=|(weight p u-linearWeight p u)*V p u+(linearWeight p u*V p u-(linearWeight p u)^2*main p u)| := by congr 1;ring
      _≤_ := h.trans (by linarith only [hA,hB])
  · have h := ThetaDiagonalSingleRow.original hu hup (by omega)
    change |weight p u*V p u-(linearWeight p u)^2*main p u|≤A at h
    exact h.trans (by linarith only [hB,hm₀])

#print axioms uniform
end
end Arxiv.«2501.03234».ThetaDiagonalRowCancellation
