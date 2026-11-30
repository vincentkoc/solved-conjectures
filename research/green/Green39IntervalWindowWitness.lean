import Green39IntervalWindowCost
import Green39PrimeWindowScales

/-! # Fixed cyclic intervals above the k log k window -/

open Real Filter Topology Finset Green39CouponWindowScale Green39CyclicGaps
open Green39IndependentSliceProbability
open scoped Pointwise Classical

namespace Green39IntervalWindowWitness

private theorem level_small (b : ℝ) : Tendsto (fun k : ℕ => (log k+b)/(k:ℝ)) atTop (𝓝 0) := by
  simpa only [pow_one, ←add_div, add_zero] using (log_loss 1).add
    (tendsto_const_nhds.div_atTop (a:=b) (tendsto_natCast_atTop_atTop (R:=ℝ)))

theorem witness (a b : ℝ) (gap : a<b) : ∀ᶠ k : ℕ in atTop, ∀ (p : ℕ) [NeZero p],
    p.sqrt=k → ∃ T : Finset (ZMod p), T.card ≤ ⌊(k:ℝ)*(log k+b)⌋₊ ∧
      chance (fun A => A+T≠univ) k ≤ exp (-a) := by
  have h := ((level_small a).const_mul 3).add
    (tendsto_const_nhds.div_atTop (a:=1+(b-a)) (tendsto_natCast_atTop_atTop (R:=ℝ)))
  simp only [mul_zero,add_zero] at h
  filter_upwards [h.eventually_lt_const (sub_pos.mpr gap),
    (level_small b).eventually_lt_const zero_lt_one,
    log_top.eventually_ge_atTop (-a),eventually_ge_atTop (2:ℕ)] with k law small level two
  intro p inst root
  let m := ⌊(k:ℝ)*(log k+b)⌋₊
  have kr : 0<(k:ℝ) := by exact_mod_cast (show 0<k by omega)
  have jr : 1≤(k:ℝ) := by exact_mod_cast (show 1≤k by omega)
  have sq : (k:ℝ)^2≤p := by exact_mod_cast (root ▸ Nat.sqrt_le' p)
  have top : (p:ℝ) ≤ ((k:ℝ)+1)^2 := by exact_mod_cast (root ▸ (Nat.lt_succ_sqrt' p).le)
  have ga : 0≤log k+a := by linarith only [level]
  have gn : 0≤(k:ℝ)*(log k+b) := mul_nonneg kr.le (by linarith only [ga,gap])
  have floor := Nat.floor_le gn
  change (m:ℝ) ≤ (k:ℝ)*(log k+b) at floor
  have less := (div_lt_iff₀ kr).mp small
  have room : m<p := by
    exact_mod_cast (show (m:ℝ)<p by nlinarith only [sq,floor,mul_lt_mul_of_pos_left less kr])
  have kl : k≤p := root ▸ Nat.sqrt_le_self p
  have k2 : 1<k := by omega
  have lo := Nat.lt_floor_add_one ((k:ℝ)*(log k+b))
  change (k:ℝ)*(log k+b)<(m:ℝ)+1 at lo
  have loss : 3*(log k+a)+(1+(b-a)) < (b-a)*k := by
    change 3*((log k+a)/(k:ℝ))+(1+(b-a))/k < b-a at law
    field_simp [kr] at law
    linarith only [law]
  have cap : (p-1:ℝ)*(log k+a) ≤ (m:ℝ)*(k-1) := by
    have p1 := mul_le_mul_of_nonneg_right top ga
    have p2 := mul_le_mul_of_nonneg_right lo.le (sub_nonneg.mpr jr)
    have p3 := mul_le_mul_of_nonneg_left loss.le kr.le
    nlinarith only [p1,p2,p3,kr.le]
  refine ⟨interval p m,?_,Green39IntervalWindowCost.finite k2 kl room a cap⟩
  exact (card_image_le.trans_eq (card_range m))

#print axioms witness

end Green39IntervalWindowWitness
