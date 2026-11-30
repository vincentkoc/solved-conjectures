import ThetaThreePrimeInteractionGap

/-! Logarithmic scales at the integer square root. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaFloorRootLogScale
open ThetaThreePrimeInteractionGap (sqrt_grows)

lemma grows : Tendsto (fun H : ℕ => log (H.sqrt:ℝ)) atTop atTop :=
  tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp sqrt_grows)

lemma constant (b : ℝ) : Tendsto (fun H : ℕ => b/log (H.sqrt:ℝ)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop grows

theorem original : Tendsto (fun H : ℕ => log (H:ℝ)/log (H.sqrt:ℝ)) atTop (𝓝 2) := by
  have up := (constant (log 4)).const_add 2
  rw [add_zero] at up
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up
  all_goals filter_upwards [sqrt_grows.eventually (eventually_ge_atTop 2)] with H hh
  all_goals let x : ℝ := H.sqrt
  all_goals have xp : 0<x := Nat.cast_pos.mpr (by omega)
  all_goals have xl : 0<log x := log_pos (Nat.one_lt_cast.mpr hh)
  · have lo : x^2≤(H:ℝ) := by dsimp only [x];exact_mod_cast (show H.sqrt^2≤H by simpa only [sq] using Nat.sqrt_le H)
    have l := log_le_log (sq_pos_of_pos xp) lo
    rw [log_pow] at l
    exact (le_div_iff₀ xl).mpr (by norm_num at l;exact l)
  · have hp : 0<(H:ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (fun e => by subst H;norm_num at hh))
    have bound : (H:ℝ)≤4*x^2 := by
      have a : H≤(2*H.sqrt)^2 := (Nat.lt_succ_sqrt' H).le.trans (Nat.pow_le_pow_left (by omega) 2)
      dsimp only [x]
      exact_mod_cast (show H≤4*H.sqrt^2 by nlinarith only [a])
    have l := log_le_log hp bound
    rw [log_mul (by norm_num) (pow_ne_zero _ xp.ne'),log_pow] at l
    change log (H:ℝ)/log x≤2+log 4/log x
    apply (div_le_iff₀ xl).mpr
    rw [add_mul,div_mul_cancel₀ _ xl.ne']
    norm_num at l
    linarith only [l]

end Arxiv.«2501.03234».ThetaFloorRootLogScale
#print axioms Arxiv.«2501.03234».ThetaFloorRootLogScale.original
