import ThetaRectangleScales

/-! Selecting the reciprocal-prefix discrepancy at the denominator power cutoff. -/
noncomputable section
open Real
namespace Arxiv.«2501.03234».ThetaFourthMomentRadius
open ThetaRectangleScales (radius)
open ThetaReciprocalCutoff (cutoff)

def errorRate (p : ℕ) (a s : ℝ) := 4*(p:ℝ)^((2+3*s-3*a)/4)

theorem selected {p : ℕ} (pp : 1<p) {a s : ℝ} (ha : 0<a) (ha' : a<1)
    (hH : 1+(harmonic (p/2):ℝ)≤(p:ℝ)^s) :
    0<cutoff p a ∧ 0≤errorRate p a s ∧
      6*(p:ℝ)^2*(1+(harmonic (p/2):ℝ))^3≤(errorRate p a s)^4*(cutoff p a:ℝ)^3 := by
  have p1 : 1<(p:ℝ) := by exact_mod_cast pp
  have pos : 0<(p:ℝ) := zero_lt_one.trans p1
  obtain ⟨_,_,up⟩ := radius pp ha.le ha'
  have jp : 0<cutoff p a := by
    by_contra! z
    rw [Nat.eq_zero_of_le_zero z,Nat.cast_zero,mul_zero,zero_add] at up
    exact (one_lt_rpow p1 ha).not_ge up
  refine ⟨jp,by dsimp [errorRate];positivity,?_⟩
  have j1 : 1≤(cutoff p a:ℝ) := by exact_mod_cast jp
  have jl : (p:ℝ)^a≤3*(cutoff p a:ℝ) := by linarith only [up,j1]
  have hpos : 0≤1+(harmonic (p/2):ℝ) := by dsimp only [harmonic];positivity
  have rpos : 0≤errorRate p a s := by dsimp [errorRate];positivity
  have id : (errorRate p a s)^4*((p:ℝ)^a)^3=256*((p:ℝ)^2*((p:ℝ)^s)^3) := by
    unfold errorRate
    rw [mul_pow,←rpow_mul_natCast pos.le,←rpow_mul_natCast pos.le,
      ←mul_assoc,show (4:ℝ)^4=256 by norm_num,mul_assoc,←rpow_add pos,
      ←rpow_mul_natCast pos.le,←rpow_natCast (p:ℝ) 2,mul_assoc,←rpow_add pos]
    congr 2
    ring
  have sup := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (rpow_nonneg pos.le _) jl 3) (pow_nonneg rpos 4)
  rw [id] at sup
  have cap := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpos hH 3) (sq_nonneg (p:ℝ))
  nlinarith only [sup,cap,mul_nonneg (sq_nonneg (p:ℝ)) (pow_nonneg (rpow_nonneg pos.le s) 3)]

end Arxiv.«2501.03234».ThetaFourthMomentRadius
#print axioms Arxiv.«2501.03234».ThetaFourthMomentRadius.selected
