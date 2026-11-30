import Green39PrimeFixedConfidence
import Green39PrimeAffineThreshold

/-! # Fixed centres on the prime filter and square-root slice in Green 39 -/

open Finset Filter Topology Real Green39PrimeAffineThreshold Green39IndependentSliceProbability
open Green39FixedConfidenceThreshold Green39PrimeFixedConfidence Green39PrimeCompositeSeparation
open Green39AdaptiveAffineHoles Green39CouponWindowScale
open scoped Pointwise Classical

namespace Green39PrimeFixedSource

noncomputable local instance {p : ℕ} : DecidableEq (ZMod p) := Classical.decEq _

noncomputable def prescribed (p : Prime) (T : Finset (ZMod p.val)) : ℝ :=
  let : NeZero p.val := ⟨p.property.ne_zero⟩
  chance (fun A => A+T=univ) p.val.sqrt

noncomputable def centeredCost (p : Prime) (ρ : ℝ) : ℝ :=
  let : NeZero p.val := ⟨p.property.ne_zero⟩
  let k := p.val.sqrt
  (minimum (ZMod p.val) k ρ:ℝ)/k-log k

theorem prime_window {ρ a b : ℝ} (rp : 0<ρ) (ro : ρ<1)
    (ha : a<lowerConstant ρ) (hb : upperConstant ρ<b) :
    ∀ᶠ p : Prime in atTop, a < centeredCost p ρ ∧ centeredCost p ρ ≤ b := by
  have top := sqrt_top.comp prime_order_top
  filter_upwards [top.eventually (Green39PrimeFixedConfidence.bracket rp ro ha hb),
    top.eventually (eventually_ge_atTop (1:ℕ)),top.eventually (log_top.eventually_ge_atTop (-b))]
    with p bd pos logpos
  let : NeZero p.val := ⟨p.property.ne_zero⟩
  let k := p.val.sqrt
  have kr : 0<(k:ℝ) := by exact_mod_cast (show 0<k from pos)
  obtain ⟨lo,hi⟩ := bd p.val p.property rfl
  let M := minimum (ZMod p.val) k ρ
  have up : (M:ℝ)≤k*(log k+b) := (Nat.cast_le.mpr hi).trans
    (Nat.floor_le (mul_nonneg kr.le (by linarith only [logpos])))
  have lo' : (⌊(k:ℝ)*(log k+a)⌋₊:ℝ)+1 ≤ M := by exact_mod_cast lo
  have low := (Nat.lt_floor_add_one ((k:ℝ)*(log k+a))).trans_le lo'
  change a < (M:ℝ)/k-log k ∧ (M:ℝ)/k-log k ≤ b
  constructor
  · apply (lt_sub_iff_add_lt).mpr;apply (lt_div_iff₀ kr).mpr; linarith only [low]
  · apply (sub_le_iff_le_add).mpr;apply (div_le_iff₀ kr).mpr; linarith only [up]

theorem composite_cost_fails (c : ℝ) (T : (p : Prime) → Finset (ZMod p.val))
    (cost : ∀ᶠ p : Prime in atTop, let k := p.val.sqrt
      ((T p).card:ℝ) ≤ k*(log k-log (log k)+c)) :
    Tendsto (fun p => prescribed p (T p)) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    filter_upwards with p
    exact hb.trans_le (by unfold prescribed chance;positivity)
  · intro ε eps
    filter_upwards [cost, (sqrt_top.comp prime_order_top).eventually (composite_window c eps)] with p budget bound
    let : NeZero p.val := ⟨p.property.ne_zero⟩
    exact bound p.val p.property rfl (T p) budget

#print axioms prime_window
#print axioms composite_cost_fails

end Green39PrimeFixedSource
