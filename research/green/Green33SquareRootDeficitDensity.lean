import Green33SquareRootPartition
import Green33CyclicMaximumDeficit

/-! Bounded deficits in a fixed positive squareclass have upper Banach density zero
in the root parameter. Interval starting points may vary arbitrarily with length. -/
namespace Green33SquareRootSieve
open Finset Filter Green33OrderSieve Green33AbelianDefect
open scoped Classical Topology

private theorem gap_density (H a j:ℕ) (ap:0 < a) (b:ℕ→ℕ) (small:j ≤ H+2) :
    Tendsto (fun V:ℕ=>(gapRootCount H a j V (b V):ℝ)/V) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨S,ok,periodBound⟩:=quartic_period H a j ap small (show 0 < ε/4 by positivity)
  let P:=period S
  have mass:Tendsto (fun V:ℕ=>∑ p∈S,(rootPrimeCount H a p V (b V):ℝ)/V) atTop (𝓝 0) := by
    simpa using tendsto_finset_sum S (fun p hp=>prime_density H a ap b (ok p hp).1 (ok p hp).2.1)
  have high:∀ᶠ V:ℕ in atTop,(P.totient:ℝ)/(ε/4) < (V:ℝ):=tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  filter_upwards [mass.eventually_lt_const (show (0:ℝ) < ε/4 by positivity),high,eventually_ge_atTop 1]
    with V hits late vpos
  have pos:0 < (V:ℝ):=by exact_mod_cast vpos
  have raw:(gapRootCount H a j V (b V):ℝ) ≤ (∑ p∈S,(rootPrimeCount H a p V (b V):ℝ))+
      (((V/P:ℕ):ℝ)+1)*P.totient:=by exact_mod_cast gap_partition H a j V (b V) S ok
  have bulk:(∑ p∈S,(rootPrimeCount H a p V (b V):ℝ)) < (ε/4)*V := by
    apply (div_lt_iff₀ pos).mp
    simpa only [sum_div] using hits
  have tiny:(P.totient:ℝ) < (ε/4)*V := by
    linarith only [(div_lt_iff₀ (show 0 < ε/4 by positivity)).mp late]
  have dr:(((V/P:ℕ):ℝ))*(P:ℝ) ≤ V:=by exact_mod_cast Nat.div_mul_le_self V P
  have factor:=mul_le_mul_of_nonneg_left periodBound (Nat.cast_nonneg (α:=ℝ) (V/P))
  change ((V/P:ℕ):ℝ)*P.totient ≤ ((V/P:ℕ):ℝ)*(ε/4*P) at factor
  have times:=mul_le_mul_of_nonneg_left dr (show 0 ≤ ε/4 by positivity)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) pos.le)]
  apply (div_lt_iff₀ pos).mpr
  nlinarith only [raw,bulk,tiny,factor,times,mul_pos ep pos]

/-- For fixed a > 0 and H, the indices v admitting a size-a·v² full basis
in any finite abelian group with (a·v²)² ≤ 2|G|+H have density zero in every
sequence of intervals of growing length and arbitrary starting point b(V). -/
theorem squareclass_density (H a:ℕ) (ap:0 < a) (b:ℕ→ℕ) :
    Tendsto (fun V:ℕ=>(rootCount H a V (b V):ℝ)/V) atTop (𝓝 0) := by
  have upper:Tendsto (fun V:ℕ=>∑ j∈range (H+3),(gapRootCount H a j V (b V):ℝ)/V) atTop (𝓝 0) := by
    simpa using tendsto_finset_sum (range (H+3)) (fun j hj=>gap_density H a j ap b (by have:=mem_range.mp hj;omega))
  apply squeeze_zero (fun V=>div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _ upper
  intro V
  rw [←sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast all_gaps H a V (b V)

#print axioms squareclass_density
end Green33SquareRootSieve
