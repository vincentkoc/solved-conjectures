import Green39PeriodicCoverSizes
import Green39CriticalDivisors
import Green39CriticalCosetRates
import Green39FixedOrderExpansion
import Green39MinimumProfileBounds

/-! # Rounding the terminal random covering cost to the group-order divisors -/

open Finset Filter Topology Real Green39PeriodicCoverSizes Green39ListExpansionMinimum
open Green39TerminalStationaryMinimum Green39ManySetCoverCatalogue Green39IndependentSliceProbability
open Green39FullCoverPeriods Green39TripleEntropy
open scoped Classical Pointwise

namespace Green39TerminalArithmeticWindow

theorem budget_room {b : ℝ} (bp : 0 < b) :
    ∀ᶠ k : ℕ in atTop, ⌈b*k*log k⌉₊ ≤ k*k := by
  have top := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [top.eventually (polynomial_domination (b:=1) zero_lt_one bp 1),
    eventually_ge_atTop (1:ℕ)] with k bound kp
  have kr : (0:ℝ) < k := by exact_mod_cast kp
  change b*(log (k:ℝ))^1 ≤ exp (1*log k) at bound
  rw [pow_one,one_mul,exp_log kr] at bound
  apply Nat.ceil_le.mpr
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_left bound kr.le]

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

def bracket (ε : ℝ) (k : ℕ) (A : Finset G) : Prop :=
  ceiling (Fintype.card G) k ⌈(1-ε)*k*log k⌉₊ ≤ terminal k A ∧
    terminal k A ≤ ceiling (Fintype.card G) k ⌈(1+ε)*k*log k⌉₊

set_option maxHeartbeats 450000 in
theorem uniform_rate {ε : ℝ} (ep : 0 < ε) (small : ε < 1) :
    ∀ᶠ k : ℕ in atTop,∀ (G : Type*) [Fintype G] [AddCommGroup G] [DecidableEq G],
      (Fintype.card G).sqrt=k → chance (fun A : Finset G => ¬bracket ε k A) k ≤
        2/(k:ℝ)+4*exp (-(ε/2)*log k) := by
  obtain ⟨h,lar⟩ := exists_nat_gt (1/ε)
  have hp : 0 < h := by exact_mod_cast (show (0:ℝ) < 1/ε by positivity).trans lar
  have gap : 1/((h:ℝ)+1) < ε := by
    have prod := (div_lt_iff₀ ep).mp lar
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith only [prod,ep]
  have lows := Green39FixedOrderExpansion.uniform_rate h hp (d:=1-ε) (by linarith) (by linarith)
  have ups := Green39CriticalCosetRates.upper_rate (a:=1+ε/2) (b:=1+ε) (by linarith) (by linarith)
  filter_upwards [lows,ups,budget_room (b:=1+ε) (by linarith),eventually_ge_atTop (1:ℕ)]
    with k low high room kp
  intro G _ _ dec eq
  have same : dec=(fun x y : G => Classical.propDecidable (x=y)) := Subsingleton.elim _ _
  subst dec
  let N := Fintype.card G
  let L := ⌈(1+ε)*k*log k⌉₊
  let U := ceiling N k L
  have fit : k ≤ N := eq ▸ Nat.sqrt_le_self _
  have volume : L ≤ N := room.trans (eq ▸ Nat.sqrt_le _)
  obtain ⟨minU,_,d,dn,kd,du⟩ := spec fit volume
  obtain ⟨H,hH⟩ := Green39CriticalDivisors.realize d G (kp.trans kd) dn
  obtain ⟨T,per,cap,fail⟩ := high G eq H (kd.trans_eq hH.symm)
  have td : d ∣ T.card := hH ▸ period_dvd T H per
  have cap' : T.card ≤ U := multiple_le td du (hH ▸ cap) minU
  have large : k ≤ Nat.card (periods T) := (kd.trans_eq hH.symm).trans
    (Nat.card_le_card_of_injective (AddSubgroup.inclusion per) (AddSubgroup.inclusion_injective _))
  let bad := smallMany (G:=G) k h ⌊(1-ε)*k*log k⌋₊
  have inc : chance (fun A : Finset G => ¬bracket ε k A) k ≤ chance (fun A => bad A ∨ A+T≠univ) k := by
    apply Green39TypicalDifferenceSet.chance_mono
    intro A no
    by_contra! good
    have ne : A.Nonempty := by
      by_contra! empty
      have yes : (0:G)∈A+T := good.2.symm ▸ mem_univ _
      simp [empty] at yes
    apply no
    constructor
    · apply minimal _ (terminal_eligible ne fit)
      apply Nat.ceil_le.mpr
      have early := Green39MinimumProfileBounds.base_lower ne fit good.1
      exact early.le.trans (by exact_mod_cast (minimum_le (r:=h) ne fit))
    · exact le_of_stationary ⟨T,good.2,large,cap'⟩
  apply inc.trans ((Green39SharpAffineHoles.chance_or ..).trans ?_)
  simpa only [add_sub_cancel_left] using add_le_add (low G eq) fail

#print axioms budget_room
#print axioms uniform_rate

end Green39TerminalArithmeticWindow
