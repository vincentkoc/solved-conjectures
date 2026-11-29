import ThetaDiagonalHarmonicRate

/-! Uniformly locating the last odd multiple controls the logarithmic main term of one row. -/
namespace Arxiv.«2501.03234».ThetaMultipleHarmonicError
open Real Finset ThetaDivisibleDiagonal ThetaDiagonalHarmonicRate
noncomputable section

theorem spacing {p u : ℕ} (hu : 0<u) (hul : u<p) :
    let m := multiplierCount p u
    0< m ∧ p≤(2*m+1)*u ∧ 2*m*u≤p+u ∧ p≤4*m*u := by
  let k := (p-1)/u
  let m := multiplierCount p u
  have hk : 1≤k := (Nat.le_div_iff_mul_le hu).mpr (by omega)
  have h₁ : k*u≤p := (Nat.div_mul_le_self _ _).trans (Nat.sub_le ..)
  have h₂ : p≤(k+1)*u := by
    have H := (Nat.div_lt_iff_lt_mul hu).mp (show (p-1)/u<k+1 from Nat.lt_succ_self k)
    omega
  have H : 2*m≤k+1 ∧ k≤2*m ∧ 0< m := by dsimp [m,k,multiplierCount] at *;omega
  have hl : p≤(2*m+1)*u := h₂.trans (Nat.mul_le_mul_right u (by omega))
  exact ⟨H.2.2,hl,(Nat.mul_le_mul_right u H.1).trans (by rw [Nat.add_mul,one_mul];omega),
    hl.trans (Nat.mul_le_mul_right u (by omega))⟩

theorem log_shift {x y z : ℝ} (hx : 0<x) (hy : 0<y) (hz : 0≤z) (hxy : x≤y+z)
    (hyx : y≤x+z) (hy' : y≤2*x) : |log x-log y|≤2*z/y := by
  have hl := log_le_sub_one_of_pos (div_pos hy hx)
  have hh := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hy.ne' hx.ne'] at hl
  rw [log_div hx.ne' hy.ne'] at hh
  rw [abs_le]
  constructor
  · have ht : y/x-1≤z/x := by field_simp;linarith only [hyx]
    have h : z/x≤2*z/y := by
      rw [div_le_div_iff₀ hx hy]
      nlinarith only [mul_le_mul_of_nonneg_left hy' hz]
    linarith only [hl,ht,h]
  · apply hh.trans
    field_simp
    linarith

theorem row {p u : ℕ} (hu : 0<u) (hul : u<p) :
    |oddHarmonic (multiplierCount p u)-(log (p:ℝ)+eulerMascheroniConstant+log 2-log u)/2| ≤
      3*(u:ℝ)/p := by
  let m := multiplierCount p u
  obtain ⟨hm,hL,hU,hB⟩ := spacing hu hul
  have hm' : 0<(m:ℝ) := by exact_mod_cast hm
  have hu' : 0<(u:ℝ) := by exact_mod_cast hu
  have hp' : 0<(p:ℝ) := by exact_mod_cast hu.trans hul
  have hL' : (p:ℝ)≤(2*m+1)*(u:ℝ) := by exact_mod_cast hL
  have hU' : 2*(m:ℝ)*u≤p+u := by exact_mod_cast hU
  have hB' : (p:ℝ)≤4*(m:ℝ)*u := by exact_mod_cast hB
  have lg := log_shift (x:=2*(m:ℝ)*u) (y:=p) (z:=u) (by positivity) hp' hu'.le hU'
    (by nlinarith only [hL']) (by nlinarith only [hB'])
  rw [log_mul (by positivity) hu'.ne'] at lg
  have herror := original hm
  change |oddHarmonic m-log (2*(m:ℝ))/2-_|≤_ at herror
  have hm2 : 1/(2*(m:ℝ))≤2*(u:ℝ)/p := by
    rw [div_le_div_iff₀ (by positivity) hp'];nlinarith only [hB']
  change |oddHarmonic m-(log (p:ℝ)+eulerMascheroniConstant+log 2-log u)/2|≤_
  change |oddHarmonic m-log (2*(m:ℝ))/2-(eulerMascheroniConstant+log 2)/2|≤1/(2*(m:ℝ)) at herror
  rw [mul_div_assoc 2] at lg hm2
  rw [mul_div_assoc 3]
  rw [abs_le] at lg herror ⊢
  constructor <;> linarith only [lg.1,lg.2,herror.1,herror.2,hm2]

#print axioms row
end
end Arxiv.«2501.03234».ThetaMultipleHarmonicError
