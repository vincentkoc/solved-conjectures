import Erdos478StartHeightPrimeCount

/-! # Rational reconstruction height at almost all primes, simultaneously over all gaps -/
namespace Erdos478.RationalStarts
open Finset Real Filter Topology PrimeSpacing
open scoped Classical
noncomputable section

/-- Every rational lift of every actual collision start obeys the same lower bound. -/
def LargeHeights (c : ℝ) (p : ℕ) : Prop :=
  ∀ i k : ℕ, Collision p i k → 2≤k → ∀ (a : ℤ) (b : ℕ), 0<b → (a:ZMod p)=(b:ZMod p)*i →
    (p:ℝ)<(((a.natAbs+1)*b*k^2:ℕ):ℝ)*(log p)^c

theorem heights_iff {p : ℕ} (hp : p.Prime) (c : ℝ) : LargeHeights c p ↔ ¬SmallLift p (logCut c p) := by
  have pos := rpow_pos_of_pos (log_pos (Nat.one_lt_cast.mpr hp.one_lt)) c
  have cut := div_nonneg (Nat.cast_nonneg (α:=ℝ) p) pos.le
  constructor
  · intro good
    rintro ⟨i,k,h,hk,a,b,hb,lift,small⟩
    exact (good i k h hk a b hb lift).not_ge ((le_div_iff₀ pos).mp ((Nat.le_floor_iff cut).mp small))
  · intro no i k h hk a b hb lift
    by_contra! le
    exact no ⟨i,k,h,hk,a,b,hb,lift,Nat.le_floor ((le_div_iff₀ pos).mpr le)⟩

private theorem cost_ratio {X c : ℝ} (hx : 1<X) :
    (costConstant*X*(log X)^3/(log X/2)^c)/X=(costConstant*(2:ℝ)^c)/(log X)^(c-3) := by
  have ll := log_pos hx
  rw [div_rpow ll.le (by norm_num),rpow_sub ll,show (3:ℝ)=(3:ℕ) by norm_num,rpow_natCast]
  field_simp [rpow_pos_of_pos ll c |>.ne', (by linarith : X≠0),
    rpow_pos_of_pos (by norm_num : (0:ℝ)<2) c |>.ne',ll.ne']

theorem small_density_zero {c : ℝ} (hc : 3<c) :
    Tendsto (fun X : ℕ => ((badPrimes (logCut c) X).card:ℝ)/X.primeCounting) atTop (𝓝 0) := by
  have lg : Tendsto (fun X : ℕ => log X) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have cost : Tendsto (fun X : ℕ => (costConstant*(2:ℝ)^c)/(log X)^(c-3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (by linarith : 0<c-3)).comp lg)
  apply density_zero_of_count (W:=fun X => costConstant*(X:ℝ)*(log X)^3/(log X/2)^c)
  · filter_upwards [eventually_ge_atTop 4,lg.eventually_ge_atTop 2] with X large enough
    exact bad_count (by linarith) large enough
  · apply cost.congr'
    filter_upwards [eventually_ge_atTop 2] with X hx
    exact (cost_ratio (c:=c) (by exact_mod_cast hx : (1:ℝ)<X)).symm

theorem large_height_density {c : ℝ} (hc : 3<c) :
    Tendsto (fun X => primeFraction X (LargeHeights c)) atTop (𝓝 1) := by
  have base := small_density_zero hc
  have complement := fraction_complement (fun p => SmallLift p (logCut c p))
  apply (show Tendsto (fun X : ℕ => 1-((badPrimes (logCut c) X).card:ℝ)/X.primeCounting)
    atTop (𝓝 1) by simpa using tendsto_const_nhds.sub base).congr'
  filter_upwards [complement] with X hx
  change 1-primeFraction X (fun p => SmallLift p (logCut c p))=_
  rw [←hx]
  unfold primeFraction
  congr 2
  apply congrArg Finset.card
  ext p
  simp only [mem_filter]
  exact and_congr_right fun hp => (heights_iff (Nat.mem_primesLE.mp hp).2 c).symm

#print axioms LargeHeights
#print axioms heights_iff
#print axioms small_density_zero
#print axioms large_height_density
end
end Erdos478.RationalStarts
