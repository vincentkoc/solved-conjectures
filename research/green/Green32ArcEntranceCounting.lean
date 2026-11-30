import Green32DilateMaxGapCertificate
import Green39SpacingAvoidanceSandwich

/-! # Upper tail for the largest empty interval among prescribed dilations -/

namespace Green32ArcEntranceCounting

open Finset Green32DilateGapArcs Green32DisjointArcTiling Green32DilateMaxGapCertificate
open Green32WindowSliceVariance Real
open scoped Classical Pointwise

variable {p : ℕ} [Fact p.Prime]

theorem bounds (I : Finset (ZMod p)) (nz : ∀ d∈I,d≠0) {K L : ℕ} (pos : 0<K) (fit : L≤p)
    (k : ℕ) :
    (successes I (L+K) k).card ≤ I.card*(p/K+2)*(p-L).choose k := by
  let T := I ×ˢ range (p/K+2)
  let W (v : ZMod p × ℕ) := tile v.1 K L v.2
  have sub : successes I (L+K) k ⊆ hit univ k T W := by
    intro A h
    obtain ⟨sz,d,di,a,dis⟩ := mem_filter.mp h
    obtain ⟨j,hj,step⟩ := net d a (nz d di) pos L
    apply mem_biUnion.mpr
    refine ⟨(d,j),mem_product.mpr ⟨di,hj⟩,(membership ..).mpr ?_⟩
    exact ⟨subset_univ _,(mem_powersetCard.mp sz).2,dis.mono_right step⟩
  have sizes (v : ZMod p × ℕ) (hv : v∈T) : (avoiding univ k (W v)).card=(p-L).choose k := by
    have e : (W v).card=L := size _ _ (nz v.1 (mem_product.mp hv).1) fit
    simp [avoiding,card_sdiff_of_subset (subset_univ _),e]
  exact (card_le_card sub).trans ((card_biUnion_le).trans_eq (by rw [sum_congr rfl sizes];simp [T,mul_assoc]))

theorem upper (I : Finset (ZMod p)) (nz : ∀ d∈I,d≠0) {K L k : ℕ} (pos : 0<K) (room : L+k<p) :
    chance I (L+K) k ≤ (I.card:ℝ)*(p/K+2:ℕ)*exp (-((L:ℝ)*k/p)) := by
  have h := bounds I nz pos (show L≤p by omega) k
  have dec := (Green39SpacingAvoidanceSandwich.sandwich room).2
  unfold chance
  calc
    _ ≤ ((I.card:ℝ)*(p/K+2:ℕ)*((p-L).choose k:ℝ))/(p.choose k:ℝ) := by
      exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)
    _ = (I.card:ℝ)*(p/K+2:ℕ)*(((p-L).choose k:ℝ)/(p.choose k:ℝ)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left dec (by positivity)

theorem probability_le_one (I : Finset (ZMod p)) (L k : ℕ) : chance I L k ≤ 1 := by
  have h := card_filter_le ((univ : Finset (ZMod p)).powersetCard k) (event I L)
  have e : (successes I L k).card ≤ p.choose k := by simpa [successes] using h
  unfold chance;exact div_le_one_of_le₀ (Nat.cast_le.mpr e) (by positivity)

theorem monotone_length (I : Finset (ZMod p)) {L M : ℕ} (le : L≤M) (k : ℕ) :
    chance I M k ≤ chance I L k := by
  unfold chance
  apply div_le_div_of_nonneg_right (Nat.cast_le.mpr (card_le_card ?_)) (by positivity)
  intro A h
  obtain ⟨sz,d,di,a,dis⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨sz,d,di,a,dis.mono_right (image_subset_image (range_mono le))⟩

end Green32ArcEntranceCounting

#print axioms Green32ArcEntranceCounting.upper
#print axioms Green32ArcEntranceCounting.monotone_length
