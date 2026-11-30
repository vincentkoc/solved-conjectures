import Green51RateMonotonicity
import Green51DensityBlockFractions

/-! # Combining blocks at two exponential densities -/

open scoped Pointwise

open Filter Topology
namespace Green51ExponentialDensityRate

theorem mixed_block_weight {g h a : ℝ} (order : g≤h) (low : 0≤a) (hi : a≤1) (n : ℕ) :
    weight ((1-a)*g+a*h) n≤weight g (left_block a n)*weight h (right_block a n) := by
  unfold weight
  rw [←Real.exp_add]
  apply Real.exp_le_exp.mpr
  have eqn : (left_block a n:ℝ)+right_block a n=n := by exact_mod_cast block_partition low hi n
  have room := Nat.floor_le (mul_nonneg low (Nat.cast_nonneg n))
  have pay := mul_le_mul_of_nonneg_right (show (right_block a n:ℝ)≤a*n from room) (sub_nonneg.mpr order)
  nlinarith only [pay,congrArg (fun x : ℝ => g*x) eqn]

theorem mixed_dimension {g h a : ℝ} (pos : 0≤g) (order : g≤h) (low : 0≤a) (hi : a≤1) (n : ℕ) :
    Green51.guaranteedMaxCosetDim n (weight ((1-a)*g+a*h) n) ≤
    Green51.guaranteedMaxCosetDim (left_block a n) (weight g (left_block a n))+
      Green51.guaranteedMaxCosetDim (right_block a n) (weight h (right_block a n)) := by
  let i := left_block a n
  let j := right_block a n
  have wh : weight g i*weight h j≤1 := (mul_le_mul (weight_le_one pos i) (weight_le_one (pos.trans order) j)
    (weight_pos h j).le zero_le_one).trans_eq (one_mul 1)
  have joint := product_bound (m:=i) (n:=j) (weight_pos g i).le (weight_pos h j).le (weight_le_one pos i) (weight_le_one (pos.trans order) j)
  rw [show i+j=n from block_partition low hi n] at joint
  exact (monotone_density (mixed_block_weight order low hi n) wh).trans joint

theorem sharing_bound {g h a : ℝ} (pos : 0≤g) (order : g≤h) (low : 0<a) (high : a<1) :
    dimension_rate ((1-a)*g+a*h)≤(1-a)*dimension_rate g+a*dimension_rate h := by
  have mp : 0≤(1-a)*g+a*h := add_nonneg (mul_nonneg (sub_nonneg.mpr high.le) pos) (mul_nonneg low.le (pos.trans order))
  have left := (left_ratio low.le high.le).mul ((rate_limit pos).comp (left_grows low.le high))
  have right := (right_ratio low.le).mul ((rate_limit (pos.trans order)).comp (right_grows low))
  apply le_of_tendsto_of_tendsto (rate_limit mp) (left.add right)
  filter_upwards [eventually_gt_atTop 0,(left_grows low.le high).eventually_gt_atTop 0,(right_grows low).eventually_gt_atTop 0] with n hn il jr
  let i := left_block a n
  let j := right_block a n
  have ni : (i:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt il)
  have nj : (j:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt jr)
  have nn : (n:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have for_blocks := mixed_dimension pos order low.le high.le n
  change (Green51.guaranteedMaxCosetDim n (weight ((1-a)*g+a*h) n):ℝ)/n≤
    i/(n:ℝ)*((Green51.guaranteedMaxCosetDim i (weight g i):ℝ)/i)+
    j/(n:ℝ)*((Green51.guaranteedMaxCosetDim j (weight h j):ℝ)/j)
  have real : (Green51.guaranteedMaxCosetDim n (weight ((1-a)*g+a*h) n):ℝ)≤
    (Green51.guaranteedMaxCosetDim i (weight g i):ℝ)+Green51.guaranteedMaxCosetDim j (weight h j) := by exact_mod_cast for_blocks
  calc
    _ ≤ ((Green51.guaranteedMaxCosetDim i (weight g i):ℝ)+Green51.guaranteedMaxCosetDim j (weight h j))/n :=
      div_le_div_of_nonneg_right real (Nat.cast_nonneg _)
    _ = _ := by field_simp

end Green51ExponentialDensityRate

#print axioms Green51ExponentialDensityRate.mixed_block_weight
#print axioms Green51ExponentialDensityRate.mixed_dimension
#print axioms Green51ExponentialDensityRate.sharing_bound
