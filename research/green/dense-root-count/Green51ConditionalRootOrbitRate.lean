import Green51DenseRootOrbitRate
import Green51DenseOneHoleDenominator

/-! # The conditional exponential rate for a second root orbit at half size -/

open scoped Pointwise

namespace Green51ExceptionalRoots
open Green51BoundaryPairs Green51OneHoleRoots Green51HyperplaneAsymptotic Filter Real
open scoped Topology Pointwise

theorem denominator_log {m U : ℕ} (hm : 0< m) (lo : 2^(4*m)≤ U) (hi : U≤(8*m)*2^(4*m)) :
    let h : ℝ := 8*m
    Real.log 2/2 ≤ Real.log U/h ∧ Real.log U/h ≤ Real.log 2/2+Real.log h/h := by
  dsimp only
  let h : ℝ := 8*m
  have hp : 0< h := by dsimp [h]; positivity
  have z : 0< U := lt_of_lt_of_le (pow_pos (by decide) _) lo
  have rn : 0<(U:ℝ) := by exact_mod_cast z
  have a : (2:ℝ)^(4*m)≤ U := by exact_mod_cast lo
  have b : (U:ℝ)≤ h*2^(4*m) := by dsimp [h]; exact_mod_cast hi
  have x := Real.log_le_log (by positivity) a
  have y := Real.log_le_log rn b
  rw [Real.log_pow] at x
  rw [Real.log_mul hp.ne' (by positivity),Real.log_pow] at y
  push_cast at x y
  change Real.log 2/2 ≤ Real.log U/h ∧ Real.log U/h ≤ Real.log 2/2+Real.log h/h
  rw [le_div_iff₀ hp,div_le_iff₀ hp,add_mul,div_mul_cancel₀ _ hp.ne']
  dsimp [h] at *
  constructor <;> linarith

theorem density_log :
    Tendsto (fun n => Real.log (uniqueRows (Half n) (4*scale n)).card/((8:ℝ)*scale n)) atTop (𝓝 (Real.log 2/2)) := by
  have gn : Tendsto scale atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1<(2:ℕ))
  have grow : Tendsto (fun n => (8:ℝ)*scale n) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num) (tendsto_natCast_atTop_atTop.comp gn)
  have term := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero.comp grow
  have hi := (tendsto_const_nhds (x:=Real.log 2/2) (f:=atTop (α:=ℕ))).add term
  simp only [add_zero,Real.rpow_one] at hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hi
  · filter_upwards [gn.eventually_ge_atTop 16] with n h
    obtain ⟨a,b⟩ := positive_denominator h (half_size n)
    exact (denominator_log (by omega) a b).1
  · filter_upwards [gn.eventually_ge_atTop 16] with n h
    obtain ⟨a,b⟩ := positive_denominator h (half_size n)
    exact (denominator_log (by omega) a b).2

theorem conditional_rate :
    Tendsto (fun n => Real.log ((dense_count n:ℝ)/(uniqueRows (Half n) (4*scale n)).card)/((8:ℝ)*scale n))
      atTop (𝓝 (-Real.log 2/8)) := by
  have lim := dense_count_rate.sub density_log
  have value : Real.log 8/8-Real.log 2/2= -Real.log 2/8 := by
    rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow]
    norm_num
    ring
  rw [value] at lim
  apply lim.congr'
  filter_upwards [eventually_ge_atTop 8] with n hn
  have lo := lower_of_dimension (V:=Half n) (by simp [Half]) hn
  have p : 0< dense_count n := by
    change 0<(irregularRows (Half n) (4*2^n)).card
    have := pow_pos (by decide : 0<(8:ℕ)) (2^n)
    omega
  have sub : dense_count n≤(uniqueRows (Half n) (4*scale n)).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have p' := p.trans_le sub
  have a : (dense_count n:ℝ)≠0 := by exact_mod_cast p.ne'
  have b : ((uniqueRows (Half n) (4*scale n)).card:ℝ)≠0 := by exact_mod_cast p'.ne'
  change _/_-_/_=_
  rw [Real.log_div a b,sub_div]

end Green51ExceptionalRoots

#print axioms Green51ExceptionalRoots.denominator_log
#print axioms Green51ExceptionalRoots.density_log
#print axioms Green51ExceptionalRoots.conditional_rate
