import Green39CriticalPeriodProfile
import Green39CriticalDivisors

/-! # All growing orders on square-order abelian groups -/

open Finset Filter Topology Real Green39CriticalPeriodProfile Green39IndependentSliceProbability
open scoped Classical Pointwise

namespace Green39AllSquareOrders

theorem concentration (r₀ : ℕ→ℕ) (grow : Tendsto r₀ atTop atTop) {ε η : ℝ} (ep : 0 < ε) (hp : 0 < η) :
    ∀ᶠ k : ℕ in atTop,∀ (G : Type*) [Fintype G] [AddCommGroup G] [DecidableEq G],
      Fintype.card G=k^2 → chance (deviates (G:=G) ε k (r₀ k)) k < η := by
  obtain ⟨h,_,prob⟩ := law ep hp
  have top := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [prob,grow.eventually_ge_atTop h,top.eventually_ge_atTop (4/ε),eventually_ge_atTop (1:ℕ)]
    with k bound limit large kp
  intro G _ _ _ square
  have root : (Fintype.card G).sqrt=k := by simp [square]
  obtain ⟨H,cardH⟩ := Green39CriticalDivisors.realize k G kp ⟨k,by rw [square,pow_two]⟩
  have logbig := (div_le_iff₀ ep).mp large
  change 4 ≤ log (k:ℝ)*ε at logbig
  have per : (Nat.card H:ℝ) ≤ (ε/4)*k*log k := by
    rw [cardH]
    nlinarith only [mul_le_mul_of_nonneg_right logbig (Nat.cast_nonneg (α:=ℝ) k)]
  have rare := bound G root ⟨H,cardH.ge,per⟩
  apply lt_of_le_of_lt (Green39TypicalDifferenceSet.chance_mono k ?_) rare
  rintro A ⟨r,hr,yes⟩
  exact ⟨r,limit.trans hr,yes⟩

#print axioms concentration

end Green39AllSquareOrders
