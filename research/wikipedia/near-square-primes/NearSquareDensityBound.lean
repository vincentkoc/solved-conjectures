import NearSquareEulerFactors

/-! # A numerical lower bound for the ordinary squarefree density -/

open Finset Filter
open scoped Topology
namespace PrimesAndPerfectSquares.SquarefreeDensity

theorem truncation_density_bounds {d : ℕ} (hd : 0<d) (a : ℕ) {K : ℕ} (hK : 0<K) :
    mass d a (cutoff K) - 2*(d:ℝ)/K ≤ density d a ∧ density d a ≤ mass d a (cutoff K) := by
  obtain ⟨hB,hpi⟩ := dilation_ratios hd a
  have he := ((hB.const_mul 2).div_const (K:ℝ)).add (hpi.const_mul 2)
  have ht := (finite_density d a (cutoff K)).sub he
  simp only [mul_zero,add_zero] at ht
  constructor
  · apply le_of_tendsto_of_tendsto' ht (progression_density hd a)
    intro N
    have h := div_le_div_of_nonneg_right (truncation_error hd a N hK) (Nat.cast_nonneg N)
    exact sub_le_iff_le_add.mpr (h.trans_eq (by ring))
  · exact ciInf_le ⟨0,fun _ ⟨k,h⟩ => h ▸ mass_nonneg d a (cutoff k)⟩ K

def rationalFactor (p : Nat.Primes) : ℚ := 1 - (if (p:ℕ)%4=1 then 2 else 0)/(p:ℚ)^2

theorem factor_cast (p : Nat.Primes) : (rationalFactor p : ℝ) = ordinaryFactor p := by
  unfold rationalFactor ordinaryFactor
  split_ifs <;> push_cast <;> rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
private theorem finite_certificate : (8/9 : ℚ)+2/400 < ∏ p ∈ cutoff 400, rationalFactor p := by
  decide +kernel

theorem ordinary_lower : (8/9:ℝ) < eulerDensity := by
  have h := (truncation_density_bounds (d := 1) (by decide) 0 (K := 400) (by decide)).1
  have he : mass 1 0 (cutoff 400) = ((∏ p ∈ cutoff 400, rationalFactor p : ℚ):ℝ) := by
    rw [Rat.cast_prod]
    exact Finset.prod_congr rfl (fun p _ => (mass_coprime 0 p p.prop.not_dvd_one).trans (factor_cast p).symm)
  rw [he,ordinary_mass] at h
  have hc : (8/9 : ℝ)+2/400 < ((∏ p ∈ cutoff 400, rationalFactor p : ℚ):ℝ) := by
    have z := (Rat.cast_lt (K := ℝ)).mpr finite_certificate
    simpa only [Rat.cast_add,Rat.cast_div,Rat.cast_ofNat] using z
  rw [Rat.cast_prod] at hc
  norm_num at h
  linarith

end PrimesAndPerfectSquares.SquarefreeDensity

#print axioms PrimesAndPerfectSquares.SquarefreeDensity.truncation_density_bounds
#print axioms PrimesAndPerfectSquares.SquarefreeDensity.factor_cast
#print axioms PrimesAndPerfectSquares.SquarefreeDensity.ordinary_lower
