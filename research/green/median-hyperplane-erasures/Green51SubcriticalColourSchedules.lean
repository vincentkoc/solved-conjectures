import Green51PartitionExponentialScales

/-! # Colour schedules below the square-root exponent -/

open scoped Pointwise

open Filter Real Green51PartitionFailure
open scoped Topology
namespace Green51PartitionConcentration

theorem subcritical_colours {L : ℕ → ℕ} {β : ℝ} (gap : 2*β<log 2)
    (many : ∀ᶠ n in atTop,2 ≤ L n) (rate : Tendsto (fun n : ℕ => log (L n:ℝ)/n) atTop (𝓝 β)) :
    ∀ᶠ n in atTop,2 ≤ L n ∧ 2*(L n)^2*(n+1)^5 ≤ 2^n := by
  have pos := many.mono (fun _ h => lt_of_lt_of_le (by decide : 0<2) h)
  have room := colour_scale L β pos rate
  have cost := rate_polynomial 2 (by norm_num) 5
  filter_upwards [cost.eventually_lt room (by linarith : (0:ℝ)<log 2-2*β),many,eventually_ge_atTop 1] with n cmp hl hn
  have np : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have lp : 0<(L n:ℝ) := by exact_mod_cast (show 0<L n by omega)
  have logs := (div_lt_div_iff_of_pos_right np).mp cmp
  have strict := (log_lt_log_iff (by positivity) (by positivity)).mp logs
  have bound := (lt_div_iff₀ (sq_pos_of_pos lp)).mp strict
  refine ⟨hl,?_⟩
  exact_mod_cast (show 2*(L n:ℝ)^2*((n:ℝ)+1)^5 ≤ (2:ℝ)^n by linarith only [bound])

theorem fixed_colour_room (L : ℕ) (h : 2 ≤ L) :
    ∀ᶠ n in atTop,2 ≤ L ∧ 2*L^2*(n+1)^5 ≤ 2^n :=
  subcritical_colours (L:=fun _ => L) (β:=0) (by simpa using log_pos (by norm_num : (1:ℝ)<2))
    (.of_forall fun _ => h) (tendsto_const_div_atTop_nhds_zero_nat (log (L:ℝ)))

end Green51PartitionConcentration

#print axioms Green51PartitionConcentration.subcritical_colours
#print axioms Green51PartitionConcentration.fixed_colour_room
