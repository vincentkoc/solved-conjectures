import ThetaOddDilatedMoments
import Mathlib.NumberTheory.ZetaValues

/-! Explicit even-zeta coefficients, including the odd Euler factor. -/
namespace Arxiv.«2501.03234».ThetaDiagonalBernoulliValues
open Real Finset ThetaCotangentDefectPolynomial ThetaCotangentDefectSeries ThetaOuterCotangentMass
open ThetaOddDilatedMoments
noncomputable section

def evenValue (r : ℕ) := (-1:ℝ)^(r+2)*2^(2*r+1)*π^(2*r+2)*
    (bernoulli (2*r+2):ℝ)/(2*r+2).factorial

theorem coefficient_eq (r : ℕ) : coefficient r=evenValue r := by
  have hs := (hasSum_nat_add_iff' 1).mpr (hasSum_zeta_nat (k:=r+1) (by omega))
  have h : 2*(r+1)=2*r+2 := by omega
  have hh : HasSum (fun j : ℕ => ((base j)^(2*r+2))⁻¹) (evenValue r) := by
    simpa [evenValue,h,show 2*r+2-1=2*r+1 by omega,base,one_div] using hs
  exact hh.tsum_eq

theorem odd_eq (r : ℕ) : oddZeta r=(1-((2:ℝ)^(2*r+2))⁻¹)*coefficient r := by
  let f := fun j : ℕ => ((base j)^(2*r+2))⁻¹
  have h : Summable f := coefficients r
  have he := h.comp_injective (show Function.Injective (fun j : ℕ => 2*j) by intro a b hab;change 2*a=2*b at hab;omega)
  have ho := h.comp_injective (show Function.Injective (fun j : ℕ => 2*j+1) by intro a b hab;change 2*a+1=2*b+1 at hab;omega)
  have H := (he.hasSum.even_add_odd ho.hasSum).unique h.hasSum
  have e : (∑' j : ℕ,f (2*j))=oddZeta r := by
    apply tsum_congr;intro j;dsimp [f,base,u];push_cast;rfl
  have o : (∑' j : ℕ,f (2*j+1))=((2:ℝ)^(2*r+2))⁻¹*coefficient r := by
    rw [coefficient,←tsum_mul_left]
    apply tsum_congr;intro j
    dsimp [f,base];push_cast
    rw [show 2*(j:ℝ)+1+1=2*((j:ℝ)+1) by ring,mul_pow,mul_inv_rev];ring
  change (∑' j : ℕ,f (2*j))+(∑' j : ℕ,f (2*j+1))=coefficient r at H
  rw [e,o] at H;linarith only [H]

#print axioms coefficient_eq
#print axioms odd_eq
end
end Arxiv.«2501.03234».ThetaDiagonalBernoulliValues
