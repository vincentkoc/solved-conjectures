import Erdos478CriticalWindowScale

/-! Uniform control of arbitrary, possibly nonmonotone, prime-dependent span cutoffs. -/
namespace Erdos478.MaximalWindows
open Finset Real Filter Topology
open scoped Classical
noncomputable section

def highPrimes (X : ℕ) := (Nat.primesLE X).filter fun p : ℕ => sqrt (X:ℝ)≤p
def cap (b : ℕ→ℕ) (X : ℕ) := max 1 ((highPrimes X).sup fun p => min (b p) p)

theorem cap_pos (b : ℕ→ℕ) (X : ℕ) : 0<cap b X := (by decide : 0<1).trans_le (le_max_left ..)

theorem cap_le {X : ℕ} (hx : 1≤X) (b : ℕ→ℕ) : cap b X≤X := by
  apply max_le hx
  exact Finset.sup_le fun p hp => (min_le_right ..).trans (Nat.mem_primesLE.mp (mem_filter.mp hp).1).1

theorem trunc_le_cap (b : ℕ→ℕ) {p X : ℕ} (mem : p∈Nat.primesLE X) (high : sqrt (X:ℝ)≤p) :
    min (b p) p≤cap b X :=
  (Finset.le_sup (s:=highPrimes X) (f:=fun p => min (b p) p) (mem_filter.mpr ⟨mem,high⟩)).trans (le_max_right ..)

theorem maximal_trunc (p B : ℕ) : maximalLoss p (min B p)=maximalLoss p B := by
  apply le_antisymm (maximal_mono p (min_le_left ..))
  apply maximal_le (maximal_nonneg ..)
  intro H a hH bound ha endpt
  exact excess_le_maximal hH (le_min bound (by omega)) ha endpt

theorem cap_negligible {b : ℕ→ℕ} (small : Tendsto (fun n : ℕ => (b n:ℝ)/scale n) atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => (cap b X:ℝ)/scale X) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have sm := small.eventually_lt_const (show 0<ε/4 by positivity)
  obtain ⟨N,hN⟩ := eventually_atTop.mp sm
  have inv : Tendsto (fun X : ℕ => 1/scale X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop scale_grows
  filter_upwards [inv.eventually_lt_const (show 0<ε/2 by positivity),
    eventually_ge_atTop (max 4 (N^2)),scale_grows.eventually_gt_atTop 0] with X one lx sx
  have X4 : 4≤X := (le_max_left ..).trans lx
  have XN : N^2≤X := (le_max_right ..).trans lx
  have base : (1:ℝ)≤ε/2*scale X := ((div_lt_iff₀ sx).mp one).le
  have per (p : ℕ) (hp : p∈highPrimes X) : (min (b p) p:ℕ)≤⌊ε/2*scale X⌋₊ := by
    obtain ⟨inP,hi⟩ := mem_filter.mp hp
    have sqrtN : (N:ℝ)≤sqrt X := (le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mpr (by exact_mod_cast XN)
    have n : N≤p := by exact_mod_cast sqrtN.trans hi
    have prime := (Nat.mem_primesLE.mp inP).2
    have den : 0<scale p := by
      unfold scale
      exact rpow_pos_of_pos (div_pos (Nat.cast_pos.mpr prime.pos) (log_pos (Nat.one_lt_cast.mpr prime.one_lt))) _
    have term := (div_lt_iff₀ den).mp (hN p n)
    have sc := scale_at_large_prime (by omega : 2≤X) (Nat.mem_primesLE.mp inP).1 hi
    apply Nat.le_floor
    have st := mul_le_mul_of_nonneg_left sc (show 0≤ε/4 by positivity)
    have mn : ((min (b p) p:ℕ):ℝ)≤b p := Nat.cast_le.mpr (min_le_left ..)
    linarith only [term,st,mn]
  have bound : cap b X≤⌊ε/2*scale X⌋₊ := max_le (Nat.le_floor (by exact_mod_cast base)) (Finset.sup_le per)
  have realBound := (Nat.cast_le.mpr bound : (cap b X:ℝ)≤(⌊ε/2*scale X⌋₊:ℝ)).trans
    (Nat.floor_le (mul_nonneg (by positivity) sx.le))
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) sx.le)]
  exact ((div_le_iff₀ sx).mpr realBound).trans_lt (by linarith)

#print axioms highPrimes
#print axioms cap
#print axioms cap_pos
#print axioms cap_le
#print axioms trunc_le_cap
#print axioms maximal_trunc
#print axioms cap_negligible
end
end Erdos478.MaximalWindows