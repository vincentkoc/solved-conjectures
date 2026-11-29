import HosoyaPrimeAtomResidues

/-! A fixed positive density survives the large-prime error for every
locally admissible class of the same Fibonacci return modulus. -/
namespace Arxiv.«2211.10788».PrimeGcdAtoms
open Finset Filter Topology Real IndexDivisors ShiftedGcdLaw ShiftedPrimeTails
noncomputable section

def sieveScale (K : ℕ) : ℝ := 2*exp 4*log ((K:ℝ)^2)

theorem scaled_tail_limit (A d : ℕ) :
    Tendsto (fun K : ℕ => ((d:ℝ)+1)*rankTail K*A*(sieveScale K)^3) atTop (𝓝 0) := by
  have top := tendsto_natCast_atTop_atTop (R:=ℝ)
  have p (j : ℕ) : Tendsto (fun K : ℕ => log (K:ℝ)^j/(K:ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (tendsto_pow_log_div_mul_add_atTop 1 0 j one_ne_zero).comp top
  let C := ((d:ℝ)+1)*(2*exp 4)*40*A*(4*exp 4)^3
  have l := (((p 3).const_mul 2).add (p 4)).const_mul C
  simp only [mul_zero,add_zero] at l
  apply l.congr
  intro K
  dsimp [C,rankTail,sieveScale]
  rw [Real.log_pow]
  push_cast
  ring

theorem candidate_density_lower :
    ∀ᶠ K : ℕ in atTop,∀ {A a : ℕ},0<A → a<A → 2∣A → ∀ c : ℕ,
      (1/(sieveScale K)^3)/(A:ℝ) ≤ ((candidates A a c (K^2)).card:ℝ)/(A*roughProduct A (K^2)).totient := by
  have top : Tendsto (fun K : ℕ => K^2) atTop atTop := tendsto_pow_atTop (by decide)
  filter_upwards [top.eventually rough_sifted_lower] with K lower
  intro A a ap lt ev c
  let P := roughProduct A (K^2)
  have pp : 0<(P:ℝ) := by exact_mod_cast roughProduct_pos A (K^2)
  have ar : 0<(A:ℝ) := by exact_mod_cast ap
  have mp : 0<(A*P).totient := Nat.totient_pos.mpr (Nat.mul_pos ap (roughProduct_pos ..))
  have low := lower A c ev
  rw [candidate_card lt]
  calc
    _ ≤ (((sifted P c).card:ℝ)/P)/A := div_le_div_of_nonneg_right
      (by simpa only [sieveScale,Nat.cast_pow,div_pow,one_pow] using low) ar.le
    _ = ((sifted P c).card:ℝ)/(A*P:ℕ) := by push_cast;ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast mp) (by exact_mod_cast Nat.totient_le (A*P))

#print axioms scaled_tail_limit
#print axioms candidate_density_lower
end
end Arxiv.«2211.10788».PrimeGcdAtoms
