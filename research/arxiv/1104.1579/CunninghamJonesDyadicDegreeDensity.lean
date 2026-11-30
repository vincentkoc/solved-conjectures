import CunninghamJonesCompositeDegreeExceptions

/-! A density-zero exceptional set of odd parts lifts to a density-zero set of positive degrees. -/
namespace CunninghamChain.JonesFactorCounting
open Nat Finset Filter
open scoped Classical Topology
noncomputable section

theorem dyadic_lift_exception_bound (P : ℕ→Prop) (E : Finset ℕ) (X K : ℕ)
    (lift : ∀ d,Odd d → d≤X → d∉E → ∀ h,P (2^h*d)) :
    ((Icc 1 X).filter (fun j => ¬P j)).card≤K*E.card+X/2^K := by
  let low := ((range K) ×ˢ E).image (fun z : ℕ×ℕ => 2^z.1*z.2)
  let high := (Icc 1 (X/2^K)).image (fun b => 2^K*b)
  have sub : (Icc 1 X).filter (fun j => ¬P j)⊆ low∪high := by
    intro j hj
    obtain ⟨hr,bad⟩ := mem_filter.mp hj
    obtain ⟨jp,jx⟩ := mem_Icc.mp hr
    obtain ⟨h,d,odd,eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : j≠0)
    by_cases cut : h<K
    · have dx : d≤X := (Nat.le_mul_of_pos_left d (Nat.two_pow_pos h)).trans (eq ▸ jx)
      have exc : d∈E := by
        by_contra no
        exact bad (eq ▸ lift d odd dx no h)
      exact mem_union_left _ (mem_image.mpr ⟨(h,d),mem_product.mpr ⟨mem_range.mpr cut,exc⟩,eq.symm⟩)
    · have dv : 2^K∣j := eq ▸ (pow_dvd_pow 2 (by omega : K≤h)).trans (dvd_mul_right ..)
      obtain ⟨b,hb⟩ := dv
      have bp : 0<b := by by_contra! z;simp [Nat.eq_zero_of_le_zero z] at hb;omega
      have bx : b≤X/2^K := (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by simpa [mul_comm,hb] using jx)
      exact mem_union_right _ (mem_image.mpr ⟨b,mem_Icc.mpr ⟨bp,bx⟩,hb.symm⟩)
  have a : low.card≤K*E.card := by
    simpa [low,card_product] using (Finset.card_image_le (s:=range K ×ˢ E) (f:=fun z : ℕ×ℕ => 2^z.1*z.2))
  have b : high.card≤X/2^K := by
    simpa [high,Nat.card_Icc] using (Finset.card_image_le (s:=Icc 1 (X/2^K)) (f:=fun b => 2^K*b))
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add a b))

theorem all_degree_density_of_odd_parts (P : ℕ→Prop) (E : ℕ→Finset ℕ)
    (thin : Tendsto (fun X : ℕ => ((E X).card:ℝ)/X) atTop (𝓝 0))
    (tower : ∀ᶠ X in atTop,∀ d,Odd d → d≤X → d∉E X → ∀ h,P (2^h*d)) :
    Tendsto (fun X : ℕ => (((Icc 1 X).filter P).card:ℝ)/X) atTop (𝓝 1) := by
  have bad : Tendsto (fun X : ℕ => (((Icc 1 X).filter (fun j => ¬P j)).card:ℝ)/X) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    constructor
    · intro a neg
      exact Eventually.of_forall fun X => lt_of_lt_of_le neg (by positivity)
    · intro ε eps
      obtain ⟨K,hK⟩ := exists_pow_lt_of_lt_one (by linarith : 0<ε/2) (by norm_num : (1/2:ℝ)<1)
      have lim := thin.const_mul (K:ℝ)
      rw [mul_zero] at lim
      filter_upwards [tower,lim.eventually_lt_const (by linarith : 0<ε/2),eventually_ge_atTop (1:ℕ)] with X lift small xp
      have xx : 0<(X:ℝ) := by exact_mod_cast xp
      have raw := dyadic_lift_exception_bound P (E X) X K lift
      have pay := div_le_div_of_nonneg_right ((Nat.cast_le (α:=ℝ)).mpr raw) xx.le
      push_cast at pay
      have tail : ((X/2^K:ℕ):ℝ)/X≤(1/2:ℝ)^K := by
        have h := div_le_div_of_nonneg_right (Nat.cast_div_le (α:=ℝ) (m:=X) (n:=2^K)) xx.le
        push_cast at h
        calc _ ≤ _ := h
             _ = (1/2:ℝ)^K := by rw [div_pow,one_pow];field_simp
      change (K:ℝ)*(((E X).card:ℝ)/X)<ε/2 at small
      rw [add_div,mul_div_assoc] at pay
      linarith
  have H := (tendsto_const_nhds (x:=(1:ℝ))).sub bad
  rw [sub_zero] at H
  apply H.congr'
  filter_upwards [eventually_ge_atTop (1:ℕ)] with X xp
  have xne : (X:ℝ)≠0 := by exact_mod_cast (show X≠0 by omega)
  have eq := Finset.card_filter_add_card_filter_not (s:=Icc 1 X) (p:=P)
  simp only [Nat.card_Icc,Nat.add_sub_cancel] at eq
  have re : (((Icc 1 X).filter P).card:ℝ)+((Icc 1 X).filter (fun j => ¬P j)).card=X := by exact_mod_cast eq
  change 1-_/((X:ℝ))=_/_
  field_simp
  linarith only [re]

#print axioms dyadic_lift_exception_bound
#print axioms all_degree_density_of_odd_parts
end
end CunninghamChain.JonesFactorCounting
