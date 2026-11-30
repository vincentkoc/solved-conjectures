import ThetaFourthMomentRectangle
import ThetaFourthMomentRadius

/-! Power budget for the fourth-moment rectangle. -/
namespace Arxiv.«2501.03234».ThetaFourthMomentPowerBudget
open Real ThetaRectangleScales ThetaReciprocalCutoff ThetaHorizontalBlockMoment
open ThetaFourthMomentRadius ThetaFourthMomentSignEnvelope
open ThetaFourthMomentDenominatorStrip (price)
open ThetaRectanglePrimeBound (residual)
noncomputable section

theorem bound {p : ℕ} [Fact p.Prime] (odd : p%2=1) {a b s : ℝ}
    (ha : 0<a) (ha' : a<1) (hb : 0≤b) (hb' : b<1)
    (hH : 1+(harmonic (p/2):ℝ)≤(p:ℝ)^s) (hD : (divisorMax p:ℝ)≤(p:ℝ)^s) :
    |residual p (cutoff p a) (cutoff p b)|≤
      8*(p:ℝ)^(1/2+s-a)+576*(p:ℝ)^((2+3*s-3*a)/4+3*s)
      +16*(p:ℝ)^(3*s-b)+2*(p:ℝ)^(a+b-1) := by
  have pp := (Fact.out : p.Prime).one_lt
  have pos : 0<(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have p1 : 1≤(p:ℝ) := by exact_mod_cast pp.le
  obtain ⟨jpos,rpos,sc⟩ := selected pp ha ha' hH
  obtain ⟨jmax,jU,jL⟩ := radius pp ha.le ha'
  obtain ⟨kmax,kU,kL⟩ := radius pp hb hb'
  apply (ThetaFourthMomentRectangle.finite odd jpos jmax kmax rpos sc).trans
  let H := (harmonic (p/2):ℝ)
  let P := (p:ℝ)^s
  let Q := (p:ℝ)^((2+3*s-3*a)/4)
  have h0 : 0≤H := harmonic_nonneg _
  have h1 : 1+H≤P := hH
  have h2 : H≤P := by linarith
  have h3 : H+3≤3*P := by linarith
  have h4 : 0≤Q := rpow_nonneg pos.le _
  have sq : (p.sqrt:ℝ)≤(p:ℝ)^(1/2:ℝ) := by
    simpa only [Real.sqrt_eq_rpow] using (Real.nat_sqrt_le_real_sqrt (a:=p))
  have sq1 : 1≤(p:ℝ)^(1/2:ℝ) := one_le_rpow p1 (by norm_num)
  have fixed : fixedCost p≤4*(p:ℝ)^(1/2:ℝ) := by unfold fixedCost;linarith
  have hr : rate p (errorRate p a s)≤288*P*Q := by
    change 24*(H+3)*(4*Q)≤_
    nlinarith only [mul_le_mul_of_nonneg_right h3 h4]
  have lower : 0≤fixedCost p := by unfold fixedCost;positivity
  have rate0 := ThetaFourthMomentDenominatorStrip.rate_nonneg (p:=p) rpos
  have price0 : 0≤price p (cutoff p a) (errorRate p a s) := by unfold price; positivity
  calc
    _ ≤ 2*P*(4*(p:ℝ)^(1/2:ℝ)/(p:ℝ)^a+288*P*Q*P)+
        4*P*(2*P)^2/(p:ℝ)^b+2*(p:ℝ)^a*(p:ℝ)^b/p := by
          unfold price
          change 2*H*(_/_+_*(1+H))+4*_*(2*H)^2/_+_≤_
          gcongr
    _ = _ := by
      dsimp only [P,Q]
      rw [rpow_sub pos,rpow_add pos,rpow_add pos,rpow_sub pos,rpow_sub pos,rpow_add pos,rpow_one,
        show 3*s=s*3 by ring,rpow_mul pos.le,show (3:ℝ)=((3:ℕ):ℝ) by norm_num,rpow_natCast]
      ring

#print axioms bound
end
end Arxiv.«2501.03234».ThetaFourthMomentPowerBudget
