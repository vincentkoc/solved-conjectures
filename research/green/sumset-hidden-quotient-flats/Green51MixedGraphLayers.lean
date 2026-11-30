import Green51RankLayerWeights

/-! # Rank layers for mixed graph incidences in the reduced dimension -/

open scoped Pointwise

namespace Green51HiddenQuotientExperiments
open Finset Module Real Green53BasisHoles Green51FixedCodimensionFlats
open scoped Classical

noncomputable def mixedRanks (n r k h : ℕ) : ℝ := ∑ f : Hom n r,
    (ratio r (r-finrank (ZMod 2) f.range))^k*(2:ℝ)^((r-finrank (ZMod 2) f.range)*h)

theorem weighted_layers (n r k h : ℕ) :
    mixedRanks n r k h=∑ j∈range (r+1),layer n r j*((ratio r (r-j))^k*(2:ℝ)^((r-j)*h)) := by
  let index (f : Hom n r) := finrank (ZMod 2) f.range
  have room : ∀ f∈(univ : Finset (Hom n r)),index f∈range (r+1) := by
    intro f _
    have a : index f≤ r := (Submodule.finrank_le f.range).trans_eq (finrank_fin_fun ..)
    exact mem_range.mpr (by omega)
  have eq := sum_fiberwise_of_maps_to' room (fun j => (ratio r (r-j))^k*(2:ℝ)^((r-j)*h))
  simpa only [mixedRanks,layer,index,sum_const,nsmul_eq_mul] using eq.symm

theorem reduced_layer (b k h : ℕ) {r j : ℕ} (hj : j< r) (large : 1≤ graphMean b r k) :
    layer (b+h) r j*((ratio r (r-j))^k*(2:ℝ)^((r-j)*h))≤
      family (b+h) r*(2:ℝ)^(r*r)/(graphMean b r k)^(1/(r:ℝ)) := by
  have hr : 0< r := by omega
  have rr : 0<(r:ℝ) := by exact_mod_cast hr
  have pos := expected_pos b k hr
  have freq : layer (b+h) r j≤(2:ℝ)^(j*(b+h)+r*j) := by unfold layer;exact_mod_cast rank_layer_count (b+h) r j
  have monotone : (graphMean b r k)^(1/(r:ℝ))≤(graphMean b r k)^((r-j:ℕ)/(r:ℝ)) := by
    apply rpow_le_rpow_of_exponent_le large
    apply div_le_div_of_nonneg_right _ rr.le
    exact_mod_cast (show 1≤ r-j by omega)
  have loss := normalized_overlap b k hr (Nat.sub_le r j)
  have nn := pow_nonneg (ratio_nonneg r (r-j)) k
  have identity : j*(b+h)+r*j+b*(r-j)+(r-j)*h=r*(b+h)+r*j := calc
    _ = (j+(r-j))*(b+h)+r*j := by ring
    _ = _ := by rw [Nat.add_sub_of_le hj.le]
  apply (le_div_iff₀ (rpow_pos_of_pos pos _)).mpr
  calc
    _ = layer (b+h) r j*((graphMean b r k)^(1/(r:ℝ))*(ratio r (r-j))^k)*(2:ℝ)^((r-j)*h) := by ring
    _ ≤ (2:ℝ)^(j*(b+h)+r*j)*((graphMean b r k)^((r-j:ℕ)/(r:ℝ))*(ratio r (r-j))^k)*(2:ℝ)^((r-j)*h) := by gcongr
    _ ≤ (2:ℝ)^(j*(b+h)+r*j)*(2:ℝ)^(b*(r-j))*(2:ℝ)^((r-j)*h) := by gcongr
    _ = (2:ℝ)^(r*(b+h))*(2:ℝ)^(r*j) := by rw [←pow_add,←pow_add,identity,pow_add]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left r hj.le)) (by positivity)

theorem weighted_excess (b r k h : ℕ) (large : 1≤ graphMean b r k) : mixedRanks (b+h) r k h≤
    family (b+h) r*(1+(r:ℝ)*(2:ℝ)^(r*r)/(graphMean b r k)^(1/(r:ℝ))) := by
  rw [weighted_layers,sum_range_succ,Nat.sub_self,full_ratio,one_pow,Nat.zero_mul,pow_zero,one_mul,mul_one]
  have hi : layer (b+h) r r≤ family (b+h) r := by
    have cap := card_le_card (filter_subset (fun f : Hom (b+h) r => finrank (ZMod 2) f.range=r) univ)
    simpa [layer,family,map_count] using (Nat.cast_le (α:=ℝ)).mpr cap
  have lo := sum_le_sum (s:=range r) (fun j hj => reduced_layer b k h (mem_range.mp hj) large)
  simp only [sum_const,card_range,nsmul_eq_mul] at lo
  exact (add_le_add lo hi).trans_eq (by ring)

end Green51HiddenQuotientExperiments

#print axioms Green51HiddenQuotientExperiments.weighted_layers
#print axioms Green51HiddenQuotientExperiments.reduced_layer
#print axioms Green51HiddenQuotientExperiments.weighted_excess
