import Green39ProgressionWindowDecay
import Green39PrimeAffineThreshold
import Green39CouponWindowScale

/-! # All directions at a fixed multiple above the ordinary covering width -/

open Real Filter Finset Green39MaskSamplingInequality Green39SparseWindowQuota
open Green39MaskParameterBounds Green39IndependentSliceProbability Green39PrimeAffineThreshold
open scoped Classical Topology Pointwise

namespace Green39FullDirectionSpan

theorem hypotheses (B : ℕ) : ∀ᶠ k : ℕ in atTop,
    6 ≤ k ∧ 8 ≤ a B*log k ∧ 8 ≤ a B*(k:ℝ) ∧ 4*log k ≤ k ∧ 15360/(a B)^3 ≤ log k := by
  have ap := positive B
  have logs := Green39CouponWindowScale.log_top
  have ratio := Green39CouponWindowScale.log_loss 1
  filter_upwards [eventually_ge_atTop 6,logs.eventually_ge_atTop (8/a B),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (8/a B),
    ratio.eventually_lt_const (show (0:ℝ)<1/4 by norm_num),
    logs.eventually_ge_atTop (15360/(a B)^3)] with k hk hl hx r big
  have kp : 0 < (k:ℝ) := by exact_mod_cast (show 0 < k by omega)
  have a₁ := (div_le_iff₀ ap).mp hl
  have a₂ := (div_le_iff₀ ap).mp hx
  change (log (k:ℝ))^1/k < 1/4 at r
  rw [pow_one] at r
  exact ⟨hk,by linarith only [a₁],by linarith only [a₂],by linarith only [(div_lt_iff₀ kp).mp r],big⟩

theorem nested {p m M b : ℕ} [NeZero p] (fit : m ≤ M) {A : Finset (ZMod p)} :
    anyArc m b A → anyArc M b A := by
  rintro ⟨d,z,T,ne,sub,small,cover⟩
  exact ⟨d,z,T,ne,sub.trans (image_subset_image (image_subset_image (range_mono fit))),small,cover⟩

noncomputable def arcChance (p : Prime) (m b : ℕ) : ℝ :=
  let _ : Fact p.val.Prime := ⟨p.property⟩
  chance (anyArc (p:=p.val) m b) p.val.sqrt

theorem uniform (B : ℕ) : ∀ᶠ p : Prime in atTop, ∀ m ≤ width B p.val.sqrt,
    arcChance p m (B*p.val.sqrt) ≤ 1/(p.val.sqrt:ℝ) := by
  have kg := Green39AdaptiveAffineHoles.sqrt_top.comp prime_order_top
  filter_upwards [kg.eventually (hypotheses B)] with p ok
  intro m sub
  let _ : Fact p.val.Prime := ⟨p.property⟩
  obtain ⟨hk,h₁,h₂,thin,ready⟩ := ok
  have cmp := Green39TypicalDifferenceSet.chance_mono (P:=anyArc (p:=p.val) m (B*p.val.sqrt))
    (Q:=anyArc (width B p.val.sqrt) (B*p.val.sqrt)) p.val.sqrt (fun _ => nested sub)
  have h := Green39ProgressionWindowDecay.finite B hk (Nat.sqrt_le' p.val) (Nat.lt_succ_sqrt' p.val) h₁ h₂ thin ready
  have kp : 0 < (p.val.sqrt:ℝ) := by exact_mod_cast (show 0 < p.val.sqrt by dsimp at hk;omega)
  exact (cmp.trans h).trans_eq (by simp only [Function.comp_apply,exp_neg,exp_log kp,one_div])

theorem vanishing (m : Prime → ℕ) (B : ℕ) (support : ∀ᶠ p : Prime in atTop,
    m p ≤ ⌈(1+1/(256*((B:ℝ)+1)))*(p.val.sqrt:ℝ)*log p.val.sqrt⌉₊) :
    Tendsto (fun p => arcChance p (m p) (B*p.val.sqrt)) atTop (𝓝 0) := by
  have kg := Green39AdaptiveAffineHoles.sqrt_top.comp prime_order_top
  have inv := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp kg)
  refine squeeze_zero' (Eventually.of_forall fun p => by unfold arcChance chance;positivity) ?_ inv
  filter_upwards [uniform B,support] with p bound fits
  apply bound
  have eq : 1/(256*((B:ℝ)+1))=a B/8 := by
    have nz : (B:ℝ)+1 ≠ 0 := by positivity
    dsimp [a]
    field_simp
    <;> ring
  simpa only [width,eq] using fits

#print axioms hypotheses
#print axioms nested
#print axioms uniform
#print axioms vanishing

end Green39FullDirectionSpan
