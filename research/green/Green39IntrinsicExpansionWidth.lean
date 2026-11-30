import Green39BudgetExpansionDecay
import Green39FullDirectionSpan

/-! # A uniform expansion obstruction for unrestricted-shaped low-budget covers -/

open Real Filter Finset Green39BudgetExpansionBarrier Green39PrimeAffineThreshold
open Green39MaskParameterBounds Green39IndependentSliceProbability
open scoped Classical Pointwise Topology

namespace Green39IntrinsicExpansionWidth

noncomputable def probability (p : Prime) (m b : ℕ) : ℝ :=
  let _ : Fact p.val.Prime := ⟨p.property⟩
  chance (wins (p:=p.val) p.val.sqrt m b) p.val.sqrt

theorem nested {p k m M b : ℕ} [NeZero p] (fit : m ≤ M) {A : Finset (ZMod p)} :
    wins k m b A → wins k M b A := by
  rintro ⟨d,ne,T,small,full,thin⟩
  exact ⟨d,ne,T,small,full,thin.trans fit⟩

theorem uniform (B : ℕ) : ∀ᶠ p : Prime in atTop, ∀ m ≤ width B p.val.sqrt,
    probability p m (B*p.val.sqrt) ≤ 1/(p.val.sqrt:ℝ) := by
  have kg := Green39AdaptiveAffineHoles.sqrt_top.comp prime_order_top
  have warm := kg.eventually (Green39FullDirectionSpan.hypotheses B)
  have extra := kg.eventually (Green39CouponWindowScale.log_top.eventually_ge_atTop (2457600/(a B)^4))
  filter_upwards [warm,extra] with p ⟨hk,h₁,h₂,thin,_⟩ ready
  intro m sub
  let _ : Fact p.val.Prime := ⟨p.property⟩
  let k := p.val.sqrt
  have cmp := Green39TypicalDifferenceSet.chance_mono (P:=wins (p:=p.val) k m (B*k))
    (Q:=wins k (width B k) (B*k)) k (fun _ => nested sub)
  have h := Green39BudgetExpansionDecay.finite B hk (Nat.sqrt_le' p.val) (Nat.lt_succ_sqrt' p.val) h₁ h₂ thin ready
  have kp : 0 < (p.val.sqrt:ℝ) := by exact_mod_cast (show 0 < p.val.sqrt by dsimp at hk;omega)
  exact (cmp.trans h).trans_eq (by simp only [Function.comp_apply,exp_neg,exp_log kp,one_div])

theorem vanishing (B : ℕ) (m : Prime → ℕ) (lim : ∀ᶠ p : Prime in atTop,
    m p ≤ ⌈(1+1/(256*((B:ℝ)+1)))*(p.val.sqrt:ℝ)*log p.val.sqrt⌉₊) :
    Tendsto (fun p => probability p (m p) (B*p.val.sqrt)) atTop (𝓝 0) := by
  have kg := Green39AdaptiveAffineHoles.sqrt_top.comp prime_order_top
  have inv := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ) |>.comp kg)
  refine squeeze_zero' (Eventually.of_forall fun p => by unfold probability chance;positivity) ?_ inv
  filter_upwards [uniform B,lim] with p bound fits
  apply bound
  have eq : 1/(256*((B:ℝ)+1))=a B/8 := by
    have nz : (B:ℝ)+1≠0 := by positivity
    dsimp [a]
    field_simp
    <;> ring
  simpa only [width,eq] using fits

#print axioms nested
#print axioms uniform
#print axioms vanishing

end Green39IntrinsicExpansionWidth
