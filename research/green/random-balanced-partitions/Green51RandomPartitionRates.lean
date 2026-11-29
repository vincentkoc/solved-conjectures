import Green51RandomPartitionCapacity

/-! # Exponential rates of the two failure-probability bounds -/

open scoped Pointwise

open Filter Real Green51PopularBlockers
open scoped Topology
namespace Green51PartitionFailure

noncomputable def colour_volume (n L : ℕ) : ℝ := (2:ℝ)^n/(L:ℝ)^2
noncomputable def low_volume (n L : ℕ) : ℝ := colour_volume n L/(256*((n:ℝ)+1))
noncomputable def high_volume (n L b : ℕ) : ℝ := 4*(cost n b:ℝ)*colour_volume n L

theorem volume_rates (L b : ℕ → ℕ) (β : ℝ) (lp : ∀ᶠ n in atTop,0 < L n)
    (rate : Tendsto (fun n : ℕ => log (L n:ℝ)/n) atTop (𝓝 β))
    (sub : Tendsto (fun n : ℕ => (b n:ℝ)/n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => log (low_volume n (L n))/n) atTop (𝓝 (log 2-2*β)) ∧
    Tendsto (fun n : ℕ => log (high_volume n (L n) (b n))/n) atTop (𝓝 (log 2-2*β)) := by
  have pos : ∀ᶠ n in atTop,0 < colour_volume n (L n) := by
    filter_upwards [lp] with n h
    have hr : 0 < (L n:ℝ) := by exact_mod_cast h
    unfold colour_volume
    positivity
  have base := colour_scale L β lp rate
  have cp : ∀ᶠ n : ℕ in atTop,0 < (cost n (b n):ℝ) :=
    Eventually.of_forall fun n => by exact_mod_cast cost_positive n (b n)
  have high := times_constant 4 (by norm_num) cp (sublinear_cost b sub)
  constructor
  · simpa only [low_volume,sub_zero,pow_one] using rate_quotient
      (f:=fun n => colour_volume n (L n)) (g:=fun n => 256*((n:ℝ)+1)^1)
      (pos.mono (fun n h => ⟨h,by positivity⟩)) base (rate_polynomial 256 (by norm_num) 1)
  · simpa only [high_volume,zero_add] using rate_product
      (f:=fun n => 4*(cost n (b n):ℝ)) (g:=fun n => colour_volume n (L n))
      (by filter_upwards [cp,pos] with n c p;exact ⟨by positivity,p⟩) high base

theorem affordable_erasure (L t : ℕ → ℕ) {α h : ℝ} (gap : α < h)
    (lp : ∀ᶠ n in atTop,0 < L n)
    (rate : Tendsto (fun n : ℕ => log ((t n:ℝ)+1)/n) atTop (𝓝 α))
    (vol : Tendsto (fun n : ℕ => log (low_volume n (L n))/n) atTop (𝓝 h)) :
    ∀ᶠ n : ℕ in atTop,4*((n:ℝ)+1)+(2*(t n:ℝ)+1) ≤ low_volume n (L n) := by
  have pos : ∀ᶠ n in atTop,0 < low_volume n (L n) := by
    filter_upwards [lp] with n hn
    have lr : 0 < (L n:ℝ) := by exact_mod_cast hn
    unfold low_volume colour_volume
    positivity
  have pair := rate_product (f:=fun n : ℕ => 8*((n:ℝ)+1)^1) (g:=fun n => (t n:ℝ)+1)
    (Eventually.of_forall fun n => ⟨by positivity,by positivity⟩)
    (rate_polynomial 8 (by norm_num) 1) rate
  have cmp := exponential_comparison gap
    (show ∀ᶠ n : ℕ in atTop,0 < 8*((n:ℝ)+1)*((t n:ℝ)+1) ∧ 0 < low_volume n (L n) from
      pos.mono (fun n h => ⟨by positivity,h⟩)) (by simpa only [pow_one,zero_add] using pair) vol
  filter_upwards [cmp] with n h
  apply le_trans _ h
  have nt := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (Nat.cast_nonneg (α:=ℝ) (t n))
  nlinarith only [Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) (t n),nt]

end Green51PartitionFailure

#print axioms Green51PartitionFailure.colour_volume
#print axioms Green51PartitionFailure.low_volume
#print axioms Green51PartitionFailure.high_volume
#print axioms Green51PartitionFailure.volume_rates
#print axioms Green51PartitionFailure.affordable_erasure
