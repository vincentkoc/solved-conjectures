import ThetaDiagonalMomentPolynomial
import ThetaDiagonalBernoulliValues

/-! A finite Bernoulli expression approximates the third diagonal coefficient exponentially. -/
namespace Arxiv.«2501.03234».ThetaDiagonalBernoulliApproximation
open Real Set Finset Filter ThetaDiagonalThirdTerm ThetaDiagonalThirdSign ThetaAllMultiplesProfile
open ThetaDiagonalMomentPolynomial ThetaDiagonalMomentExpansion ThetaOddDilatedMoments ThetaOuterCotangentMass
open ThetaDiagonalBernoulliValues
noncomputable section

def weight (r : ℕ) := 2*evenValue r/((2:ℝ)^(2*r+1)*π)
def oddValue (r : ℕ) := (1-((2:ℝ)^(2*r+2))⁻¹)*evenValue r
def value (N : ℕ) := ∑ r∈range N,weight r*oddValue r*
    (2/π/(2*(r:ℝ)+1)-∑ s∈range N,weight s/(2*(r:ℝ)+2*(s:ℝ)+3))

theorem value_eq (N : ℕ) : value N=∑ r∈range N,factor r*oddZeta r*approx r N := by
  unfold value weight oddValue approx L factor
  simp_rw [odd_eq,ThetaDiagonalBernoulliValues.coefficient_eq]

private theorem factor_nonneg (r : ℕ) : 0≤factor r := by
  have h : 0≤ThetaCotangentDefectPolynomial.coefficient r := tsum_nonneg (fun j => by
    unfold ThetaCotangentDefectSeries.base;positivity)
  dsimp [factor];positivity

private theorem odd_bound (r : ℕ) : 0≤oddZeta r ∧ oddZeta r≤π^2/8 := by
  let f := fun j : ℕ => ((u j)^(2*r+2))⁻¹
  have hpos (j : ℕ) : 0≤f j := by dsimp [f,u];positivity
  have hle (j : ℕ) : f j≤((2*(j:ℝ)+1)^2)⁻¹ := by
    have h₁ : 1≤u j := by dsimp [u];linarith only [Nat.cast_nonneg j (α:=ℝ)]
    have hp : 0<(u j)^2 := by positivity [zero_lt_one.trans_le h₁]
    exact inv_anti₀ hp (pow_le_pow_right₀ h₁ (by omega))
  have H := ThetaDivisibleDiagonal.odd_reciprocal_square
  refine ⟨tsum_nonneg hpos,?_⟩
  exact ((Summable.of_nonneg_of_le hpos hle H.summable).tsum_le_tsum hle H.summable).trans_eq H.tsum_eq

theorem error (N : ℕ) : |value N+nextConstant|≤(1/2:ℝ)*(1/4:ℝ)^N := by
  let F := ∑ r∈range N,term r
  let d := (1/4:ℝ)^N
  have hd : 0≤d := by dsimp [d];positivity
  have hL : 0<L := by dsimp [L];positivity
  have hsum : (∑ r∈range N,factor r)≤L := by
    have h := (kernel_error N (x:=1) zero_lt_one le_rfl).1
    rw [div_one,ThetaDiagonalProfile.vanishes le_rfl,sub_zero] at h
    simpa only [poly,one_pow,mul_one,sub_nonneg] using h
  have htail : 0≤ -nextConstant-F ∧ -nextConstant-F≤d*(-nextConstant) := geometric N
  have hconst : -nextConstant≤1/2 := by
    apply le_of_tendsto ThetaDiagonalThirdTerm.original.neg
    filter_upwards [eventual_gap] with p hp
    change -(ThetaDivisibleDiagonal.divisibleDiagonal p-p*log (p:ℝ)/2-ThetaDiagonalConstant.diagonalConstant*p)≤1/2
    linarith only [hp.2]
  let e := fun r : ℕ => factor r*oddZeta r*(approx r N-moment r)
  have he (r : ℕ) : 0≤e r ∧ e r≤factor r*((π^2/8)*(d*L)) := by
    have hw := factor_nonneg r
    have hs := odd_bound r
    have hm := ThetaDiagonalMomentPolynomial.error r N
    refine ⟨mul_nonneg (mul_nonneg hw hs.1) hm.1,?_⟩
    unfold e;rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul hs.2 hm.2 hm.1 (by positivity)) hw
  have herr : value N-F=∑ r∈range N,e r := by
    rw [value_eq,show F=∑ r∈range N,term r from rfl,←sum_sub_distrib]
    apply sum_congr rfl;intro r _;dsimp [e,term];ring
  have hscale : L*((π^2/8)*(d*L))=d/2 := by dsimp [L];field_simp;ring
  have hbound : value N-F≤d/2 := by
    rw [herr,←hscale]
    calc
      _≤∑ r∈range N,factor r*((π^2/8)*(d*L)) := sum_le_sum (fun r _ => (he r).2)
      _≤_ := by rw [←sum_mul];exact mul_le_mul_of_nonneg_right hsum (by positivity)
  have hlo : 0≤value N-F := herr.ge.trans' (sum_nonneg (fun r _ => (he r).1))
  have hhi := htail.2.trans (mul_le_mul_of_nonneg_left hconst hd)
  rw [abs_le];change -((1/2)*d)≤_ ∧ _≤(1/2)*d
  constructor <;> linarith only [hlo,hbound,htail.1,hhi]

#print axioms value_eq
#print axioms error
end
end Arxiv.«2501.03234».ThetaDiagonalBernoulliApproximation
