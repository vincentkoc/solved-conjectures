import Erdos722SteinerParityBoxCover

/-! # A rigorous separation of the two Steiner subgroup growth constants -/

namespace Erdos722.SlopeLimit
open Finset Real
noncomputable section

theorem geo_sum : HasSum geo 8 := by
  have h : HasSum geo ((1-(7/8:ℝ))⁻¹) := hasSum_geometric_of_lt_one (by norm_num) (by norm_num)
  norm_num at h
  exact h

theorem large_sum : HasSum large ((1/2:ℝ)^24) := by
  apply (hasSum_nat_add_iff' 10).mp
  have zero : (∑ i∈range 10, large i)=0 := sum_eq_zero (fun i hi => by simp [large,not_le.mpr (mem_range.mp hi)])
  rw [zero,sub_zero]
  have h := (hasSum_geometric_of_lt_one (by norm_num : 0≤(1/2:ℝ)) (by norm_num : (1/2:ℝ)<1)).mul_right ((1/2:ℝ)^25)
  have eq : (1-(1/2:ℝ))⁻¹*(1/2)^25=(1/2)^24 := by norm_num
  rw [eq] at h
  apply h.congr_fun
  intro i
  rw [large,if_pos (by omega),←pow_add]

theorem product_sum {A B : Type*} {f : A → ℝ} {g : B → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b) (fp : 0≤f) (gp : 0≤g) :
    HasSum (fun z : A×B => f z.1*g z.2) (a*b) := by
  have sum := hf.summable.mul_of_nonneg hg.summable fp gp
  have eq := hf.summable.tsum_mul_tsum hg.summable sum
  rw [hf.tsum_eq,hg.tsum_eq] at eq
  exact eq ▸ sum.hasSum

theorem tail_sum : HasSum tailWeight (192*8^2*(1/2:ℝ)^24) := by
  have gg := product_sum geo_sum geo_sum geo_nonneg geo_nonneg
  have lg := product_sum large_sum geo_sum large_nonneg geo_nonneg
  have gl := product_sum geo_sum large_sum geo_nonneg large_nonneg
  have a := product_sum large_sum gg large_nonneg (fun x => mul_nonneg (geo_nonneg x.1) (geo_nonneg x.2))
  have b := product_sum geo_sum lg geo_nonneg (fun x => mul_nonneg (large_nonneg x.1) (geo_nonneg x.2))
  have c := product_sum geo_sum gl geo_nonneg (fun x => mul_nonneg (geo_nonneg x.1) (large_nonneg x.2))
  have law := ((a.add b).add c).mul_left 64
  change HasSum tailWeight (64*((1/2:ℝ)^24*(8*8)+8*((1/2)^24*8)+8*(8*(1/2)^24))) at law
  convert law using 1
  norm_num

theorem summand_sum (e : ℕ) :
    HasSum (fun z : Triple => summand e z.1 z.2.1 z.2.2) (parityConstant e) := by
  have all := limitWeight_summable e
  have core := all.prod_factor 0
  have axes := core.prod_factor 0
  change HasSum (fun z : Triple => limitWeight e (0,0,z)) _
  rw [parityConstant,all.tsum_prod,tsum_eq_single 0 (fun k hk => by simp [limitWeight,hk]),
    core.tsum_prod,tsum_eq_single 0 (fun t ht => by simp [limitWeight,ht])]
  exact axes.hasSum

theorem box_sum (e m : ℕ) : HasSum (boxWeight e m) (correction e*(boxTerm e m:ℚ)) := by
  have zero : ∀ z∉corners m, boxWeight e m z=0 := fun z h => if_neg h
  have eq : (∑' z, boxWeight e m z)=∑ z∈corners m, boxWeight e m z := tsum_eq_sum zero
  have same : (∑ z∈corners m, boxWeight e m z)=∑ z∈corners m, summand e z.1 z.2.1 z.2.2 :=
    sum_congr rfl (fun z hz => if_pos hz)
  rw [same,corners,sum_product] at eq
  simp only [sum_product] at eq
  rw [summand_box] at eq
  exact eq ▸ (summable_of_ne_finset_zero zero).hasSum

theorem constants_separated : parityConstant 1 < (2529/100:ℝ) ∧ (2529/100:ℝ)<parityConstant 0 := by
  have odd := hasSum_le (summand_cover 1) (summand_sum 1) ((box_sum 1 10).add tail_sum)
  have even := hasSum_le (box_le 0 7) (box_sum 0 7) (summand_sum 0)
  have hi : (boxTerm 1 10:ℝ)<((425/10:ℚ):ℝ) := Rat.cast_lt.mpr odd_box
  have lo : ((2529/100:ℚ):ℝ)<(boxTerm 0 7:ℝ) := Rat.cast_lt.mpr even_box
  norm_num at hi lo
  norm_num [correction] at odd even
  have pos := powTwo_pos (-(3/4:ℝ))
  have f := fourth_factor
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hi.le) pos.le]
  · linarith

#print axioms constants_separated
end
end Erdos722.SlopeLimit