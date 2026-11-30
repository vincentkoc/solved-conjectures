import BunyakovskyBrunBands
import BunyakovskySieveProduct

/-! # The number of survivors at a polynomial sieve level -/

open Finset Real CunninghamChain.BrunBlocks
namespace Bunyakovsky.AlmostPrimeValues

theorem survivor_iff (B : (p : ℕ) → Finset (ZMod p)) {N H J t : ℕ} (hH : 0 < H) :
    t ∈ survivors B N H J ↔ t<N ∧
      ∀ p : ℕ, p.Prime → H<p → p≤level H J → (t:ZMod p) ∉ B p := by
  classical
  simp only [survivors,mem_filter,mem_range,card_eq_zero]
  constructor
  · rintro ⟨ht,clear⟩
    refine ⟨ht,fun p hp hlo hhi mem => ?_⟩
    obtain ⟨i,hi⟩ := band_cover hp hlo hhi
    have h : p ∈ hits (band H i.val) B t := mem_filter.mpr ⟨hi,mem⟩
    rw [clear i] at h
    exact notMem_empty p h
  · rintro ⟨ht,clear⟩
    refine ⟨ht,fun i => filter_eq_empty_iff.mpr ?_⟩
    intro p hp
    obtain ⟨pr,lo,hi⟩ := mem_band.mp hp
    have lb : H ≤ level H i.val := by simpa only [level,pow_zero,pow_one] using (level_mono hH) (Nat.zero_le i.val)
    exact clear p pr (lb.trans_lt lo) (hi.trans ((level_mono hH) (Nat.succ_le_of_lt i.isLt)))

theorem logarithmic_brun (B : (p : ℕ) → Finset (ZMod p)) (d H N J : ℕ)
    (hH : 1 < H) (hD : 4*d^2 ≤ H) (h2 : 2*d ≤ H)
    (few : ∀ p, p.Prime → H < p → (B p).card ≤ d) :
    let Z := level H J
    (N:ℝ)*(Real.exp (-4)/(1+Real.log (Z+1)))^d / 4 ≤
      (survivors B N H J).card + ((J:ℝ)+1)*(Z:ℝ)^(8*(36*d)+28) := by
  classical
  dsimp only
  let P := (univ : Finset (Fin J)).biUnion (fun i => band H i.val)
  have pos : 0 < H := by omega
  have dis : (↑(univ : Finset (Fin J)) : Set (Fin J)).PairwiseDisjoint (fun i => band H i.val) :=
    fun i _ j _ h => band_disjoint (H:=H) (J:=J) pos h
  have all : (∏ i : Fin J, bandMass B H i) = ∏ p ∈ P, (1-density B p) := by
    dsimp only [P,bandMass]; rw [prod_biUnion dis]
  have prop : ∀ p ∈ P, p.Prime ∧ H<p ∧ p≤level H J := by
    intro p hp
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
    obtain ⟨pr,lo,up⟩ := mem_band.mp hi
    have lb : H ≤ level H i.val := by simpa only [level,pow_zero,pow_one] using (level_mono pos) (Nat.zero_le i.val)
    exact ⟨pr,lb.trans_lt lo,up.trans ((level_mono pos) (Nat.succ_le_of_lt i.isLt))⟩
  have lower := sieve_product_lower B P d H (level H J) pos hD h2
    (by change 0 < H^(2^J); positivity) prop (fun p hp ↦ few p (prop p hp).1 (prop p hp).2.1)
  rw [← all] at lower
  have cmp := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right lower (by norm_num : 0≤(2:ℝ)))
    (Nat.cast_nonneg (α:=ℝ) N)
  calc
    _ = _ := by ring
    _ ≤ _ := cmp
    _ ≤ _ := finite_brun_count B d H N J hH h2 few

end Bunyakovsky.AlmostPrimeValues

#print axioms Bunyakovsky.AlmostPrimeValues.survivor_iff
#print axioms Bunyakovsky.AlmostPrimeValues.logarithmic_brun
