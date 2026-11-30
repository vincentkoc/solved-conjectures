import Green51GraphWitnessMoments

/-! # Bound all lower-rank contributions to the graph second moment -/

open scoped Pointwise

namespace Green51FixedCodimensionFlats
open Finset Module Real Green53BasisHoles
open scoped Classical

noncomputable def layer (n r j : ℕ) : ℝ :=
  ((univ.filter (fun f : Hom n r => finrank (ZMod 2) f.range=j)).card:ℝ)

theorem ranksum_layers (n r k : ℕ) :
    ranksum n r k=∑ j∈range (r+1),layer n r j*(ratio r (r-j))^k := by
  let index (f : Hom n r) := finrank (ZMod 2) f.range
  have maps : ∀ f∈(univ : Finset (Hom n r)),index f∈range (r+1) := by
    intro f _
    have h : index f≤ r := (Submodule.finrank_le f.range).trans_eq (finrank_fin_fun ..)
    exact mem_range.mpr (by omega)
  have eq := sum_fiberwise_of_maps_to' maps (fun j => (ratio r (r-j))^k)
  simpa only [ranksum,layer,index,sum_const,nsmul_eq_mul] using eq.symm

theorem layer_bound (n k : ℕ) {r j : ℕ} (hj : j< r) (large : 1≤ graphMean n r k) :
    layer n r j*(ratio r (r-j))^k≤ family n r*(2:ℝ)^(r*r)/(graphMean n r k)^(1/(r:ℝ)) := by
  have hr : 0< r := by omega
  have rr : 0<(r:ℝ) := by exact_mod_cast hr
  have pos : 0< graphMean n r k := expected_pos n k hr
  have epos : 0<(graphMean n r k)^(1/(r:ℝ)) := rpow_pos_of_pos pos _
  have freq : layer n r j≤(2:ℝ)^(j*n+r*j) := by
    unfold layer
    exact_mod_cast rank_layer_count n r j
  have monotone : (graphMean n r k)^(1/(r:ℝ))≤(graphMean n r k)^((r-j:ℕ)/ (r:ℝ)) := by
    apply rpow_le_rpow_of_exponent_le large
    apply div_le_div_of_nonneg_right _ rr.le
    exact_mod_cast (show 1≤ r-j by omega)
  have rn : 0≤(ratio r (r-j))^k := pow_nonneg (ratio_nonneg ..) _
  have loss := normalized_overlap n k hr (Nat.sub_le r j)
  have rank_sum : j*n+n*(r-j)=r*n := by
    rw [Nat.mul_comm n (r-j),←Nat.add_mul,Nat.add_sub_of_le hj.le]
  apply (le_div_iff₀ epos).mpr
  calc
    _ = layer n r j*((graphMean n r k)^(1/(r:ℝ))*(ratio r (r-j))^k) := by ring
    _ ≤ (2:ℝ)^(j*n+r*j)*((graphMean n r k)^((r-j:ℕ)/(r:ℝ))*(ratio r (r-j))^k) := by
      gcongr
    _ ≤ (2:ℝ)^(j*n+r*j)*(2:ℝ)^(n*(r-j)) := mul_le_mul_of_nonneg_left loss (by positivity)
    _ = (2:ℝ)^(r*n)*(2:ℝ)^(r*j) := by
      rw [←pow_add,←pow_add];congr 1;omega
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left r hj.le)) (by positivity)

theorem rank_excess (n k : ℕ) {r : ℕ} (large : 1≤ graphMean n r k) :
    ranksum n r k≤ family n r*(1+(r:ℝ)*(2:ℝ)^(r*r)/(graphMean n r k)^(1/(r:ℝ))) := by
  rw [ranksum_layers,sum_range_succ,Nat.sub_self,full_ratio,one_pow,mul_one]
  have high : layer n r r≤ family n r := by
    have h := card_le_card (filter_subset (fun f : Hom n r => finrank (ZMod 2) f.range=r) univ)
    simpa [layer,family,map_count] using (Nat.cast_le (α:=ℝ)).mpr h
  have sum := sum_le_sum (s:=range r) (fun j hj => layer_bound n k (mem_range.mp hj) large)
  simp only [sum_const,card_range,nsmul_eq_mul] at sum
  calc
    _ ≤ _ := add_le_add sum high
    _ = _ := by ring

end Green51FixedCodimensionFlats

#print axioms Green51FixedCodimensionFlats.ranksum_layers
#print axioms Green51FixedCodimensionFlats.layer_bound
#print axioms Green51FixedCodimensionFlats.rank_excess
