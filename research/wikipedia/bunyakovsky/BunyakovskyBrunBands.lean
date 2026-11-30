import BunyakovskyRoughProgression

/-! # A finite Brun bound for arbitrary polynomial root classes -/

open Finset Real CunninghamChain CunninghamChain.BrunBlocks

namespace Bunyakovsky.AlmostPrimeValues

open private binMean survival_le_mean odd_bin_error finite_brun_lower from
  research.arxiv.«1104.1579».CunninghamBrunLowerSieve

noncomputable def bandMass (B : (p : ℕ) → Finset (ZMod p)) (H i : ℕ) : ℝ :=
  ∏ p ∈ band H i, (1-density B p)

noncomputable def survivors (B : (p : ℕ) → Finset (ZMod p)) (N H J : ℕ) : Finset ℕ :=
  (range N).filter (fun t ↦ ∀ i : Fin J, (hits (band H i.val) B t).card = 0)

private theorem band_estimate (B : (p : ℕ) → Finset (ZMod p)) (d H i j : ℕ)
    (hH : 1 < H) (hd : 2*d ≤ H) (few : ∀ p, p.Prime → H < p → (B p).card ≤ d) :
    let Q := band H i
    let r := 36*d+j+2
    let U := binMean Q r false B
    0 < bandMass B H i ∧ bandMass B H i ≤ U ∧ binMean Q r true B ≤ (1/(2:ℝ)^(j+2))*U := by
  dsimp only
  have hp : ∀ p ∈ band H i, p.Prime := fun p h ↦ (mem_band.mp h).1
  have hb := band_density H i d hH hd B few
  have hmass := euler_lower _ _ _ hb.1 hb.2
  have pos : 0 < bandMass B H i := (Real.exp_pos _).trans_le hmass
  have u := survival_le_mean (band H i) (36*d+j+2) hp B
  refine ⟨pos,u,?_⟩
  apply (odd_bin_error _ _ _ hp _ hb.1 hb.2).trans (mul_le_mul_of_nonneg_right ?_ (pos.le.trans u))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have e : exp (6*(4*(d:ℝ))) ≤ (2:ℝ)^(36*d) := by
    rw [show (6:ℝ)*(4*d) = 24*d by ring]
    exact sufficient_depth d
  calc
    _ ≤ (2:ℝ)^(36*d)*2^(j+2) := mul_le_mul_of_nonneg_right e (by positivity)
    _ ≤ _ := by rw [← pow_add,one_mul]; apply pow_le_pow_right₀ (by norm_num); omega

/-- The finite remainder is polynomial in the final sieving level, with an
exponent depending only on the bound for the number of forbidden classes. -/
theorem finite_brun_count (B : (p : ℕ) → Finset (ZMod p)) (d H N J : ℕ)
    (hH : 1 < H) (hd : 2*d ≤ H) (few : ∀ p, p.Prime → H < p → (B p).card ≤ d) :
    (N:ℝ)*((∏ i : Fin J, bandMass B H i)/2) ≤
      (survivors B N H J).card + ((J:ℝ)+1)*(level H J:ℝ)^(8*(36*d)+28) := by
  classical
  let Q (i : Fin J) := band H i.val
  let r (i : Fin J) := 36*d+i.rev.val+2
  let z (i : Fin J) := level H (i.val+1)
  let U (i : Fin J) := binMean (Q i) (r i) false B
  let ε (i : Fin J) := 1/(2:ℝ)^(i.rev.val+2)
  have hh : 0 < H := by omega
  have input (i : Fin J) := band_estimate B d H i.val i.rev.val hH hd few
  have ret := finite_brun_lower N Q r z (fun i ↦ pow_pos hh _)
    (band_disjoint (J:=J) hh)
    (fun i p h ↦ ⟨(mem_band.mp h).1,(mem_band.mp h).2.2⟩) B ε
    (fun i ↦ (input i).1.le.trans (input i).2.1) (fun i ↦ (input i).2.2)
  dsimp only at ret
  have mass : (∏ i : Fin J, bandMass B H i) ≤ ∏ i, U i :=
    prod_le_prod (fun i _ ↦ (input i).1.le) (fun i _ ↦ (input i).2.1)
  have half : (1/2:ℝ) ≤ 1-∑ i, ε i := by linarith only [geometric_errors J]
  have main := mul_le_mul half mass (prod_nonneg fun i _ ↦ (input i).1.le)
    ((by norm_num : (0:ℝ) ≤ 1/2).trans half)
  have b := (mul_le_mul_of_nonneg_left main (Nat.cast_nonneg N)).trans ret
  rw [Fintype.card_fin] at b
  have extra := mul_le_mul_of_nonneg_left (band_cost H J (36*d) hh) (by positivity : 0 ≤ (J:ℝ)+1)
  convert! b.trans (add_le_add (le_refl _) extra) using 1
  · ring
  · congr 2
    congr 1
    ext t
    simp only [survivors,mem_filter,Q]

end Bunyakovsky.AlmostPrimeValues

#print axioms Bunyakovsky.AlmostPrimeValues.finite_brun_count
