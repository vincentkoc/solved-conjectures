import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.PSeries

/-! A uniform geometric expansion of the cotangent loss on a half interval. -/
namespace Arxiv.«2501.03234».ThetaCotangentDefectSeries
open Real Finset
noncomputable section

def base (j : ℕ) := (j:ℝ)+1
def full (z : ℝ) (j : ℕ) := 2*z/((base j)^2-z^2)
def ratio (z : ℝ) (j : ℕ) := (z/base j)^2
def defect (z : ℝ) := 1/z-π*(cos (π*z)/sin (π*z))

theorem expansion {z : ℝ} (hz : 0<z) (hz' : z≤1/2) : HasSum (full z) (defect z) := by
  have hι : (z:ℂ)∈Complex.integerComplement := by
    rw [Complex.mem_integerComplement_iff]
    rintro ⟨n,hn⟩
    have h : (n:ℝ)=z := by exact_mod_cast hn
    have h₁ : (0:ℤ)<n := by exact_mod_cast (show 0<(n:ℝ) by linarith)
    have h₂ : n<(1:ℤ) := by exact_mod_cast (show (n:ℝ)<1 by linarith)
    omega
  have h := (summable_cotTerm hι).hasSum
  rw [show (∑' j : ℕ,cotTerm (z:ℂ) j)=(π:ℝ)*Complex.cot (π*(z:ℂ))-1/(z:ℂ) from (cot_series_rep' hι).symm] at h
  have ht : (-( (π:ℝ)*Complex.cot (π*(z:ℂ))-1/(z:ℂ)))=(defect z:ℂ) := by
    rw [defect,←Real.cot_eq_cos_div_sin]
    push_cast
    ring
  have H := h.neg
  rw [ht] at H
  have Hj (j : ℕ) : -cotTerm (z:ℂ) j = (full z j:ℂ) := by
    rw [cotTerm_identity hι,full,base];push_cast
    have hp : 0<base j-z := by dsimp [base];linarith only [hz',Nat.cast_nonneg j (α:=ℝ)]
    have hn : (z:ℂ)-((j:ℂ)+1)≠0 := by exact_mod_cast (show z-((j:ℝ)+1)≠0 by dsimp [base] at hp;linarith)
    have hp' : (z:ℂ)+((j:ℂ)+1)≠0 := by exact_mod_cast (show z+((j:ℝ)+1)≠0 by positivity)
    have hq : ((j:ℂ)+1)^2-(z:ℂ)^2≠0 := by
      exact_mod_cast (show ((j:ℝ)+1)^2-z^2≠0 by rw [sq_sub_sq];exact (mul_pos (by positivity) hp).ne')
    field_simp
    <;> ring
  have HH := Complex.hasSum_re H
  simpa only [Hj,Complex.ofReal_re] using HH

theorem bounds {z : ℝ} (hz : 0<z) (hz' : z≤1/2) (j : ℕ) :
    0≤full z j ∧ 0≤ratio z j ∧ ratio z j≤1/4 := by
  have hb : 1≤base j := by dsimp [base];linarith only [Nat.cast_nonneg j (α:=ℝ)]
  have hpos : 0<base j := zero_lt_one.trans_le hb
  have hl : 0<base j-z := by linarith
  have hq : 0<(base j)^2-z^2 := by rw [sq_sub_sq];positivity
  have hs : z/base j≤1/2 := (div_le_iff₀ hpos).mpr (by linarith)
  exact ⟨div_nonneg (by positivity) hq.le,sq_nonneg _,by
    unfold ratio
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (show 0≤1/2+z/base j by positivity)]⟩

#print axioms expansion
#print axioms bounds
end
end Arxiv.«2501.03234».ThetaCotangentDefectSeries
