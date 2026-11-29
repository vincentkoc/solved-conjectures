import Erdos478WeightedProductQuadratics

/-! # All nonnegative weights on mixed factorial products and their sign closures -/
namespace Erdos478.WeightedProducts

open Finset SignedProducts
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

def core (P : Finset K) := P \ {1,-1}

private theorem core_count {E O : Finset K} (h : Reflected E O) (free : ∀ x∈E∪O,-x≠x) :
    32*(core (products E O)).card ≤ ∑ x : K,∑ y : K,(codes (shape E O x) (shape E O y)).card := by
  let A := core (products E O)
  let C := certificates E O
  have fibres (z : K) (hz : z∈A) : 32 ≤ (C.filter fun t => decode t=z).card := by
    obtain ⟨hit,good⟩ := mem_sdiff.mp hz
    obtain ⟨⟨x,y⟩,pair,rfl⟩ := mem_image.mp hit
    obtain ⟨hx,hy⟩ := mem_product.mp pair
    exact h.fibre_bound hx hy (free _ (mem_union_left _ hx)) (free _ (mem_union_right _ hy))
      (by simpa only [mem_insert,mem_singleton] using good)
  have split (s t : Shape) : (∑ j : Code,if j∈codes s t then (1:ℕ) else 0)=(codes s t).card := by
    rw [sum_ite_mem];simp
  calc
    32*A.card = ∑ _z∈A,32 := by simp [mul_comm]
    _  ≤  ∑ z∈A,(C.filter fun t => decode t=z).card := sum_le_sum fibres
    _  ≤  C.card := by rw [sum_card_fiberwise_eq_card_filter];exact card_filter_le ..
    _ = _ := by
      dsimp only [C,certificates]
      rw [card_filter,←univ_product_univ,sum_product]
      simp_rw [split]
      rw [←univ_product_univ,sum_product]

noncomputable section

/-- The same four populations bound both cardinalities. -/
theorem simultaneous_capacities {E O : Finset K} (h : Reflected E O) (free : ∀ x∈E∪O,-x≠x) :
    ∃ e o m f : ℝ,0 ≤ e ∧ 0 ≤ o ∧ 0 ≤ m ∧ 0 ≤ f ∧ mass e o m f=(E∪O).card ∧
      32*((core (products E O)).card:ℝ) ≤ mixedCapacity e o m f ∧
      32*((core (signs (products E O))).card:ℝ) ≤ signedCapacity e o m f := by
  let k := fun x => kind (shape E O x)
  have left := (core_count h free).trans (sum_le_sum fun x _ => sum_le_sum fun y _ => code_count (shape E O x) (shape E O y))
  have right := (core_count h.sign_closed (signs_free free)).trans (sum_le_sum fun x _ => sum_le_sum fun y _ =>
    show (codes (shape (signs E) (signs O) x) (shape (signs E) (signs O) y)).card ≤ signCapacity (k x) (k y) by
      rw [saturated_shape,saturated_shape];exact saturated_codes ..)
  change _ ≤ ∑ x : K,∑ y : K,capacity (k x) (k y) at left
  rw [pair_capacity] at left
  rw [products_signs,sign_pair_capacity] at right
  have total := (weight_population k).symm.trans h.total_weight
  refine ⟨population k .even,population k .odd,population k .mixed,population k .full,
    by positivity,by positivity,by positivity,by positivity,?_,?_,?_⟩
  · unfold mass
    exact (div_eq_iff (by norm_num : (4:ℝ)≠0)).mpr (by exact_mod_cast (total.trans (Nat.mul_comm ..)))
  · have cast : 32*((core (products E O)).card:ℝ) ≤ 2*(4*(population k .even:ℝ)*population k .odd+
        4*population k .mixed*(population k .even+population k .odd)+8*population k .full*(population k .even+population k .odd)+
        3*(population k .mixed)^2+8*population k .mixed*population k .full+4*(population k .full)^2) := by exact_mod_cast left
    unfold mixedCapacity
    linarith only [cast]
  · unfold signedCapacity
    exact_mod_cast right

theorem weighted_low {E O : Finset K} (h : Reflected E O) (free : ∀ x∈E∪O,-x≠x)
    {w : ℝ} (hw : 0 ≤ w) (two : w ≤ 2) :
    (3*w+14)*(w*(core (products E O)).card+(core (signs (products E O))).card) ≤
      (w+2)*(w+4)*((E∪O).card:ℝ)^2 := by
  obtain ⟨e,o,m,f,he,ho,hm,hf,sz,P,S⟩ := simultaneous_capacities h free
  have q := low_capacity hw two he ho hm hf
  rw [sz] at q
  have sum := add_le_add (mul_le_mul_of_nonneg_left P hw) S
  have scaled := mul_le_mul_of_nonneg_left sum (show 0 ≤ 3*w+14 by positivity)
  linarith only [scaled,q]

theorem weighted_high {E O : Finset K} (h : Reflected E O) (free : ∀ x∈E∪O,-x≠x)
    {w : ℝ} (two : 2 ≤ w) :
    4*(2*w+1)*(w*(core (products E O)).card+(core (signs (products E O))).card) ≤
      (3*w+2)*(w+1)*((E∪O).card:ℝ)^2 := by
  obtain ⟨e,o,m,f,he,ho,hm,hf,sz,P,S⟩ := simultaneous_capacities h free
  have q := high_capacity two he ho hm hf
  rw [sz] at q
  have hw : 0 ≤ w := by linarith
  have sum := add_le_add (mul_le_mul_of_nonneg_left P hw) S
  have scaled := mul_le_mul_of_nonneg_left sum (show 0 ≤ 4*(2*w+1) by positivity)
  linarith only [scaled,q]

#print axioms weighted_low
#print axioms weighted_high
end
end Erdos478.WeightedProducts
