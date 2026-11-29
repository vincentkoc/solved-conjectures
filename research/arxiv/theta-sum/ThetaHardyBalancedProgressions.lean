import ThetaHardyPrimeSignBalance
import ThetaPrimeProgressions

/-! In every reduced progression the balanced large-row primes with a positive original theta sum have divergent reciprocal mass. -/
noncomputable section
open Finset Real Filter Topology
namespace Arxiv.«2501.03234».ThetaHardyBalancedProgressions
open ThetaPrimeProgressions ThetaHardyPrimeSignBalance

theorem original {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) {t ε δ : ℝ}
    (ht : 4<t) (he : 0<ε) (hd : 0<δ) :
    ¬Summable (primeRecip (fun p => (p:ZMod q)=a ∧ ¬unbalanced t ε p ∧
      |(S p:ℝ)/((p:ℝ)*log p)-1/2|<δ)) := by
  classical
  intro hg
  apply nonsummable_good_class ha hd
  have b := summable_primeRecip_of_count (unbalanced t ε) (exceptions ht he)
  apply Summable.of_nonneg_of_le (fun n => by unfold primeRecip;split_ifs <;> positivity) _ (hg.add b)
  intro p
  by_cases prime : p.Prime <;> by_cases r : (p:ZMod q)=a <;> by_cases u : unbalanced t ε p <;>
    simp [primeRecip,prime,r,u] <;> split_ifs <;> simp

theorem one_mod_eight {t ε : ℝ} (ht : 4<t) (he : 0<ε) :
    ¬Summable (primeRecip (fun p => (p:ZMod 8)=1 ∧ ¬unbalanced t ε p ∧
      |(S p:ℝ)/((p:ℝ)*log p)-1/2|<1/4)) :=
  original (isUnit_one (M:=ZMod 8)) ht he (by norm_num)

end Arxiv.«2501.03234».ThetaHardyBalancedProgressions
#print axioms Arxiv.«2501.03234».ThetaHardyBalancedProgressions.original
#print axioms Arxiv.«2501.03234».ThetaHardyBalancedProgressions.one_mod_eight
