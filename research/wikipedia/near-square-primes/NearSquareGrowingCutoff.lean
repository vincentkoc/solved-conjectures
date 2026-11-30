import NearSquareMovingPrimitiveFactors

/-! A concrete cutoff growing faster than every fixed multiple of the input-window length. -/
namespace PrimesAndPerfectSquares.PrimitiveFactors
open Finset Real Filter Asymptotics
open scoped Topology

noncomputable def sqrtLogCut (N : ℕ) : ℕ := N*(2+⌊√(log (N:ℝ))⌋₊)

theorem sqrt_log_small : SmallCutoff sqrtLogCut := by
  apply isLittleO_iff.mpr
  intro ε pos
  have l := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have s := Real.tendsto_sqrt_atTop.comp l
  filter_upwards [s.eventually_ge_atTop (2/ε),l.eventually_ge_atTop (4/ε),
    eventually_ge_atTop (2:ℕ)] with N large bigger hn
  have np : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have lp : 0<log (N:ℝ) := log_pos (by exact_mod_cast (show 1<N by omega))
  have sq := Real.sq_sqrt lp.le
  have floor := Nat.floor_le (sqrt_nonneg (log (N:ℝ)))
  change 2/ε ≤ √(log (N:ℝ)) at large
  change 4/ε ≤ log (N:ℝ) at bigger
  have scale := mul_le_mul_of_nonneg_right ((div_le_iff₀ pos).mp large) (sqrt_nonneg (log (N:ℝ)))
  have scale' : 2*√(log (N:ℝ)) ≤ ε*log N := by nlinarith only [scale,congrArg (fun t : ℝ => ε*t) sq]
  have size : 2+(⌊√(log (N:ℝ))⌋₊:ℝ) ≤ ε*log N := by linarith [(div_le_iff₀ pos).mp bigger]
  change ‖(sqrtLogCut N:ℝ)‖ ≤ ε*‖(N:ℝ)*log N‖
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg _),abs_of_pos (mul_pos np lp)]
  simp only [sqrtLogCut,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_left size np.le]

theorem sqrt_log_dominates (D : ℕ) : ∀ᶠ N : ℕ in atTop, D*N ≤ sqrtLogCut N := by
  have l := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [(Real.tendsto_sqrt_atTop.comp l).eventually_ge_atTop (D:ℝ)] with N h
  have d : D ≤ ⌊√(log (N:ℝ))⌋₊ := Nat.le_floor h
  unfold sqrtLogCut
  rw [mul_comm D]
  exact Nat.mul_le_mul_left _ (by omega)

theorem growing_window (pnt : SplitPNT) (D : ℕ) {c : ℝ} (hc : 0 ≤ c) (hc' : c<1/2) :
    ∀ᶠ N : ℕ in atTop, ∀ A : ℕ, A ≤ D*N →
      c*N < ((largeInputs A N (sqrtLogCut N)).card:ℝ) := by
  have lower := (sqrt_log_dominates 1).mono fun N h => by simpa using h
  filter_upwards [moving_count pnt sqrt_log_small lower hc hc',sqrt_log_dominates (D+1)] with N h l
  intro A a
  apply h
  rw [Nat.add_mul,one_mul] at l
  omega

#print axioms PrimesAndPerfectSquares.PrimitiveFactors.sqrt_log_small
#print axioms PrimesAndPerfectSquares.PrimitiveFactors.sqrt_log_dominates
#print axioms PrimesAndPerfectSquares.PrimitiveFactors.growing_window

end PrimesAndPerfectSquares.PrimitiveFactors
