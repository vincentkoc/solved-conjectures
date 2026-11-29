import Erdos478AnchorCostCalibration

/-! Ordinary-prime mean convergence under a high-prime denominator envelope. -/
namespace Erdos478.AnchoredMass
open Real Filter Topology MaximalWindows
noncomputable section

theorem weighted_mean {T Q D : ℕ→ℕ} {w : ℕ→ℝ} {K : ℝ}
    (short : ShortAtPrimes T (weightedScale w)) (kp : 0≤K)
    (pos : ∀ p : ℕ,p.Prime → 0<w p) (unit : ∀ᶠ X : ℕ in atTop,1≤w X)
    (compare : ∀ᶠ X : ℕ in atTop,∀ p∈highPrimes X,w X≤2*w p)
    (bound : ∀ᶠ X : ℕ in atTop,∀ p∈highPrimes X,Q p≤D X)
    (charge : ∀ᶠ X : ℕ in atTop,1+log (min (highBudget T X) (D X):ℕ)≤K*w X) :
    Tendsto (fun X : ℕ => primeMean X (fun p => worstEnergy p (T p) (Q p))) atTop (𝓝 0) := by
  let B := highBudget T
  let s := weightedScale w
  have logs : Tendsto (fun X : ℕ => log (X:ℝ)) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have root : ∀ᶠ X : ℕ in atTop,s X≤sqrt X := by
    filter_upwards [logs.eventually_ge_atTop 1,unit] with X l u using weighted_le_root l u
  obtain ⟨C,coarse⟩ := coarse_prime_budget short root
  have sp : ∀ᶠ X : ℕ in atTop,0<s X := by
    filter_upwards [eventually_ge_atTop 2,unit] with X l u using weighted_pos (by omega) (by linarith)
  have comp : ∀ᶠ X : ℕ in atTop,∀ p∈highPrimes X,s p≤2*s X := by
    filter_upwards [eventually_ge_atTop 2,unit,compare] with X l u h
    intro p hp
    exact weighted_high l hp (by linarith) (pos p (Nat.mem_primesLE.mp (Finset.mem_filter.mp hp).1).2) (h p hp)
  have dec := high_budget_small short sp comp
  have fit : ∀ᶠ X : ℕ in atTop,B X≤X := by
    filter_upwards [dec.eventually_lt_const (by norm_num : (0:ℝ)<1),sp,root,eventually_ge_atTop 2] with X small sx rt xx
    have b := (div_lt_one sx).mp small
    have x : (1:ℝ)≤X := Nat.one_le_cast.mpr (by omega)
    have sq := sq_sqrt (Nat.cast_nonneg (α:=ℝ) X)
    have cmp : sqrt (X:ℝ)≤X := by nlinarith only [x,sq,sq_nonneg (sqrt (X:ℝ)-1)]
    exact Nat.cast_le.mp ((b.le.trans rt).trans cmp)
  let L (X : ℕ) := (C:ℝ)+1+sqrt (sqrt (X:ℝ))
  have upper : ∀ᶠ X : ℕ in atTop,primeMean X (fun p => worstEnergy p (T p) (Q p))≤
      L X*((sqrt (X:ℝ)+1)/X.primeCounting)+(40/log 2)*K*((B X:ℝ)/s X)^2 := by
    filter_upwards [eventually_ge_atTop 8,chebyshev_denominator,unit,fit,bound,charge] with X l pr u cap allow fee
    have low (p : ℕ) (hp : p∈Nat.primesLE X) (sm : (p:ℝ)<sqrt X) :
        worstEnergy p (T p) (Q p)≤L X := by
      have rootp := sqrt_le_sqrt sm.le
      dsimp only [L]
      linarith only [worst_coarse p (T p) (Q p),coarse p (Nat.mem_primesLE.mp hp).2,rootp,Nat.cast_nonneg (α:=ℝ) C,sqrt_nonneg (sqrt (X:ℝ))]
    have high (p : ℕ) (hp : p∈Nat.primesLE X) (sm : sqrt (X:ℝ)≤p) :
        T p≤B X ∧ Q p≤D X := ⟨high_le_budget T hp sm,allow p (Finset.mem_filter.mpr ⟨hp,sm⟩)⟩
    apply (finite_prime_mean (by omega : 2≤X) T Q (show 0≤L X by dsimp only [L];positivity) low high).trans
    apply add_le_add le_rfl
    exact calibrated_cost l cap pr (lt_of_lt_of_le zero_lt_one u) kp fee
  have up := (small_energy_cost ((C:ℝ)+1)).add ((dec.pow 2).const_mul ((40/log 2)*K))
  simp only [zero_pow (by decide : 2≠0),mul_zero,add_zero] at up
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up
    (Eventually.of_forall fun _ => mean_nonneg (fun _ _ => worst_nonneg ..)) upper

#print axioms weighted_mean
end
end Erdos478.AnchoredMass
