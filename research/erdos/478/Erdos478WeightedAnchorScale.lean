import Erdos478PrimeBudgetEnvelope

/-! The square-root window scale with a variable logarithmic charge for rational denominators. -/
namespace Erdos478.AnchoredMass
open Finset Real Filter Topology MaximalWindows
noncomputable section

def weightedScale (w : ℕ→ℝ) (p : ℕ) := sqrt ((p:ℝ)/(log p*w p))

theorem weighted_pos {p : ℕ} {w : ℕ→ℝ} (hp : 1<p) (h : 0<w p) : 0<weightedScale w p :=
  sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr (by omega)) (mul_pos (log_pos (Nat.one_lt_cast.mpr hp)) h))

theorem weighted_le_root {p : ℕ} {w : ℕ→ℝ} (lp : 1≤log (p:ℝ)) (wp : 1≤w p) :
    weightedScale w p≤sqrt p :=
  sqrt_le_sqrt (div_le_self (Nat.cast_nonneg p) (one_le_mul_of_one_le_of_one_le lp wp))

theorem weighted_square {p : ℕ} {w : ℕ→ℝ} (hp : 1<p) (h : 0<w p) :
    (weightedScale w p)^2*(log p*w p)=p := by
  have den := mul_pos (log_pos (Nat.one_lt_cast.mpr hp)) h
  rw [weightedScale,sq_sqrt (div_nonneg (Nat.cast_nonneg p) den.le),div_mul_cancel₀ _ den.ne']

theorem weighted_high {X p : ℕ} {w : ℕ→ℝ} (hx : 2≤X) (mem : p∈highPrimes X)
    (wx : 0<w X) (wp : 0<w p) (weight : w X≤2*w p) :
    weightedScale w p≤2*weightedScale w X := by
  obtain ⟨inside,big⟩ := mem_filter.mp mem
  obtain ⟨px,prime⟩ := Nat.mem_primesLE.mp inside
  have xr : (1:ℝ)<X := by exact_mod_cast hx
  have lx := log_pos xr
  have lp := log_pos (Nat.one_lt_cast.mpr prime.one_lt : (1:ℝ)<p)
  have ll := log_le_log (sqrt_pos.mpr (by linarith : (0:ℝ)<X)) big
  rw [log_sqrt (Nat.cast_nonneg X)] at ll
  have den : log (X:ℝ)*w X≤4*(log (p:ℝ)*w p) := by
    have prod := mul_le_mul (show log (X:ℝ)≤2*log p by linarith) weight wx.le (by positivity)
    linarith only [prod]
  have cmp := mul_le_mul (Nat.cast_le.mpr px : (p:ℝ)≤X) den (mul_nonneg lx.le wx.le) (Nat.cast_nonneg X)
  have rat : (p:ℝ)/(log p*w p)≤4*((X:ℝ)/(log X*w X)) := by
    rw [←mul_div_assoc,div_le_div_iff₀ (mul_pos lp wp) (mul_pos lx wx)]
    linarith only [cmp]
  have square := sqrt_le_sqrt rat
  rw [sqrt_mul (by norm_num : (0:ℝ)≤4)] at square
  simpa only [show sqrt 4=2 by norm_num,weightedScale] using square

#print axioms weightedScale
#print axioms weighted_pos
#print axioms weighted_le_root
#print axioms weighted_square
#print axioms weighted_high
end
end Erdos478.AnchoredMass
