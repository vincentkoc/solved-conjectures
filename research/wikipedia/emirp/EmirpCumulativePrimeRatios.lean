import EmirpLeadingDigitFrequencies

/-! Passing from local prime proportions to cumulative counts through complete decades. -/
namespace Emirp.Orientation
open Finset Filter Real
open scoped Topology

private theorem propagate_lower {f g : ℕ → ℝ} {c : ℝ} (grow : Tendsto g atTop atTop)
    (inc : ∀ t<c, ∀ᶠ k : ℕ in atTop, t*(g (k+1)-g k) ≤ f (k+1)-f k)
    {l : ℝ} (lt : l<c) : ∀ᶠ k : ℕ in atTop, l<f k/g k := by
  obtain ⟨t,lo,hi⟩ := exists_between lt
  obtain ⟨K,bounds⟩ := eventually_atTop.mp (inc t hi)
  have acc (k : ℕ) (large : K≤k) : f K-t*g K ≤ f k-t*g k := by
    induction k,large using Nat.le_induction with
    | base => exact le_rfl
    | succ k h ih => linarith [bounds k h]
  filter_upwards [eventually_ge_atTop K,grow.eventually_gt_atTop 0,
    grow.eventually_gt_atTop ((t*g K-f K)/(t-l))] with k large pos big
  apply (lt_div_iff₀ pos).mpr
  have h := (div_lt_iff₀ (sub_pos.mpr lo)).mp big
  linarith [acc k large]

theorem ratio_from_increments {f g w : ℕ → ℝ} {c B : ℝ} (pos : 0<B)
    (grow : Tendsto g atTop atTop) (weights : ∀ k, 0≤w k)
    (num : Tendsto (fun k => (f (k+1)-f k)*w k) atTop (𝓝 (c*B)))
    (den : Tendsto (fun k => (g (k+1)-g k)*w k) atTop (𝓝 B)) :
    Tendsto (fun k => f k/g k) atTop (𝓝 c) := by
  have low {F : ℕ → ℝ} {C : ℝ}
      (lim : Tendsto (fun k => (F (k+1)-F k)*w k) atTop (𝓝 (C*B))) :
      ∀ l<C, ∀ᶠ k : ℕ in atTop, l<F k/g k := by
    intro l lt
    apply propagate_lower grow _ lt
    intro t ht
    have lower := (den.const_mul t).eventually_lt lim (mul_lt_mul_of_pos_right ht pos)
    filter_upwards [lower] with k le
    change t*((g (k+1)-g k)*w k)<(F (k+1)-F k)*w k at le
    rw [← mul_assoc] at le
    exact (lt_of_mul_lt_mul_right le (weights k)).le
  refine tendsto_order.mpr ⟨fun l hl => low num l hl,fun u hu => ?_⟩
  have negLim : Tendsto (fun k => ((-f (k+1))-(-f k))*w k) atTop (𝓝 ((-c)*B)) := by
    rw [neg_mul]
    apply num.neg.congr'
    filter_upwards with k
    ring
  have hi := low (F:=fun k => -f k) negLim (-u) (neg_lt_neg hu)
  filter_upwards [hi] with k h
  simpa only [neg_div,neg_lt_neg_iff] using h

theorem count_through_rows (P : ℕ → Prop) (j k : ℕ) :
    count P ((j+1)*10^k) = count P (10^k)+∑ i∈range j,row P (i+1) k := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ,← add_assoc,← ih]
    exact count_block P (Nat.mul_le_mul_right _ (Nat.le_succ _))

#print axioms Emirp.Orientation.ratio_from_increments
#print axioms Emirp.Orientation.count_through_rows

end Emirp.Orientation
