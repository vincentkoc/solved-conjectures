import ThetaRectangleScales

/-! Finite arithmetic losses for the two power cutoffs. -/
namespace Arxiv.«2501.03234».ThetaRectanglePowerBudget
open Real ThetaRectangleScales ThetaHorizontalBlockMoment ThetaReciprocalCutoff
noncomputable section

theorem budget {p : ℕ} [Fact p.Prime] {e a b s : ℝ}
    (he : 1/2≤e) (ha : 0≤a) (ha' : a<1) (hb : 0≤b) (hb' : b<1)
    (hH : 1+(harmonic (p/2):ℝ)≤(p:ℝ)^s) (hD : (divisorMax p:ℝ)≤(p:ℝ)^s) :
    2*(kernelDiscrepancy p (2*(p:ℝ)^e)+2*(p.sqrt:ℝ))*(harmonic (p/2):ℝ)/(2*(cutoff p a:ℝ)+1)
    +4*(divisorMax p:ℝ)*(2*(harmonic (p/2):ℝ))^2/(2*(cutoff p b:ℝ)+1)
    +2*(cutoff p a:ℝ)*(cutoff p b:ℝ)/p ≤
    12*(p:ℝ)^(e+3*s-a)+16*(p:ℝ)^(3*s-b)+2*(p:ℝ)^(a+b-1) := by
  have hPrime := (Fact.out : p.Prime)
  have h1 : 1≤(p:ℝ) := by exact_mod_cast hPrime.one_le
  have hp' : 0<(p:ℝ) := by exact_mod_cast hPrime.pos
  obtain ⟨hJ,hJ₁,hJ₂⟩ := radius hPrime.one_lt ha ha'
  obtain ⟨hK,hK₁,hK₂⟩ := radius hPrime.one_lt hb hb'
  let H := (harmonic (p/2):ℝ)
  have hH₀ : 0≤H := by dsimp [H,harmonic];positivity
  have hH₁ : H≤(p:ℝ)^s := by linarith only [hH]
  have hs₁ : 1≤(p:ℝ)^s := by linarith only [hH,hH₀]
  have hs₂ : 1≤((p:ℝ)^s)^2 := by nlinarith only [hs₁,sq_nonneg ((p:ℝ)^s-1)]
  have hroot : (p.sqrt:ℝ)≤(p:ℝ)^e := Real.nat_sqrt_le_real_sqrt.trans
    (by rw [Real.sqrt_eq_rpow];exact rpow_le_rpow_of_exponent_le h1 he)
  have hkernel : kernelDiscrepancy p (2*(p:ℝ)^e)+2*(p.sqrt:ℝ)≤6*(p:ℝ)^e*((p:ℝ)^s)^2 := by
    have hsq := pow_le_pow_left₀ (show 0≤1+H by positivity) hH 2
    unfold kernelDiscrepancy
    change 2*(2*(p:ℝ)^e)*(1+H)^2+2*(p.sqrt:ℝ)≤_
    nlinarith only [mul_le_mul_of_nonneg_left hsq (rpow_nonneg hp'.le e),
      mul_le_mul_of_nonneg_left hs₂ (rpow_nonneg hp'.le e),hroot]
  change 2*_*H/_+4*_*(2*H)^2/_+_≤_
  calc _ ≤ 2*(6*(p:ℝ)^e*((p:ℝ)^s)^2)*(p:ℝ)^s/(p:ℝ)^a+
             4*(p:ℝ)^s*(2*(p:ℝ)^s)^2/(p:ℝ)^b+2*(p:ℝ)^a*(p:ℝ)^b/p := by gcongr
       _ = _ := by
         rw [rpow_sub hp',rpow_add hp',rpow_sub hp',rpow_sub hp',rpow_add hp',rpow_one,
           show 3*s=s*3 by ring,rpow_mul hp'.le,show (3:ℝ)=((3:ℕ):ℝ) by norm_num,rpow_natCast]
         ring

#print axioms budget
end
end Arxiv.«2501.03234».ThetaRectanglePowerBudget
