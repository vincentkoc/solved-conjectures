import Erdos478LargeAnchorScores

/-! # Polynomial exceptional sets for simultaneous short-span factorial bounds -/
namespace Erdos478.AnchorQuotients
open Filter Topology Real
noncomputable section

def sparsePrimes (a b g : ℝ) (X : ℕ) := weightedBad (powerWindow a) (powerWindow b) (precision g) X

theorem sparse_count {a b g : ℝ} (ha : 0≤a) (hb : 0≤b) (hg : 0≤g) (ep : 0<4*a+3*b+2*g)
    (exp : 4*a+3*b+2*g<1) {X : ℕ} (hx : 2≤X) :
    ((sparsePrimes a b g X).card:ℝ)≤(1+72/(4*a+3*b+2*g))*(X:ℝ)^(4*a+3*b+2*g)+1 := by
  classical
  let e := 4*a+3*b+2*g
  let Y := (X:ℝ)^e
  let S := sparsePrimes a b g X
  let small := S.filter fun p : ℕ => (p:ℝ)<Y
  let large := S.filter fun p : ℕ => Y≤(p:ℝ)
  have xpos : (0:ℝ)<X := Nat.cast_pos.mpr (by omega)
  have logp : 0<log (X:ℝ) := log_pos (Nat.one_lt_cast.mpr (by omega))
  have yp : 0<Y := rpow_pos_of_pos xpos _
  have low : small⊆Finset.range (⌊Y⌋₊+1) := by
    intro p m
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (Finset.mem_filter.mp m).2.le))
  have lowr : (small.card:ℝ)≤Y+1 := by
    have n := Finset.card_le_card low
    rw [Finset.card_range] at n
    calc (small.card:ℝ)≤(⌊Y⌋₊:ℝ)+1 := by exact_mod_cast n
         _≤_ := by linarith [Nat.floor_le yp.le]
  have high := (weighted_high_count (powerWindow_mono ha) (powerWindow_mono hb) (precision_mono hg) (precision_nonneg g)
    (powerWindow_pos ha (by omega : 0<X)) (powerWindow_pos hb (by omega : 0<X)) yp).trans
    (span_power_bound ha hb hg exp hx)
  change (large.card:ℝ)*log ((X:ℝ)^e)≤72*Y*log X at high
  rw [log_rpow xpos] at high
  have highr : (large.card:ℝ)≤72/e*Y := by
    rw [div_mul_eq_mul_div,le_div_iff₀ ep]
    exact (mul_le_mul_iff_left₀ logp).mp (by linarith only [high] : (large.card:ℝ)*e*log X≤72*Y*log X)
  have cover : S⊆small∪large := by
    intro p m
    rcases lt_or_ge (p:ℝ) Y with lt | ge
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨m,lt⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨m,ge⟩)
  have size : (S.card:ℝ)≤small.card+large.card := by
    exact_mod_cast (Finset.card_le_card cover).trans (Finset.card_union_le ..)
  change (S.card:ℝ)≤(1+72/e)*Y+1
  linarith only [size,lowr,highr]

theorem sparse_density {a b g : ℝ} (ha : 0≤a) (hb : 0≤b) (hg : 0≤g) (exp : 4*a+3*b+2*g<1) :
    Tendsto (fun X : ℕ => ((sparsePrimes a b g X).card:ℝ)/X.primeCounting) atTop (𝓝 0) := by
  apply weighted_density (powerWindow_mono ha) (powerWindow_mono hb) (precision_mono hg) (precision_nonneg g)
    ((eventually_ge_atTop 1).mono fun _ hx => powerWindow_pos ha hx)
    ((eventually_ge_atTop 1).mono fun _ hx => powerWindow_pos hb hx)
  have decay := (isLittleO_log_rpow_atTop (sub_pos.mpr exp)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have lim : Tendsto (fun X : ℕ => 72*(log (X:ℝ)/(X:ℝ)^(1-(4*a+3*b+2*g)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using decay.const_mul 72
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
  · filter_upwards [eventually_ge_atTop 2] with X hx
    have q : (1:ℝ)≤powerWindow a X := Nat.one_le_cast.mpr (powerWindow_pos ha (by omega))
    have h : (1:ℝ)≤powerWindow b X := Nat.one_le_cast.mpr (powerWindow_pos hb (by omega))
    have l : 0≤log (2*(powerWindow a X:ℝ)*powerWindow b X) :=
      log_nonneg (by nlinarith [one_le_mul_of_one_le_of_one_le q h])
    unfold spanCost
    exact div_nonneg (mul_nonneg (precision_nonneg g X) (by positivity)) (Nat.cast_nonneg _)
  · filter_upwards [eventually_ge_atTop 2] with X hx
    have pos : (0:ℝ)<X := Nat.cast_pos.mpr (by omega)
    let e := 4*a+3*b+2*g
    have recombine : (X:ℝ)^e*(X:ℝ)^(1-e)=X := by rw [←rpow_add pos,show e+(1-e)=1 by ring,rpow_one]
    change precision g X*spanCost _ _/X≤72*(log (X:ℝ)/(X:ℝ)^(1-e))
    rw [←mul_div_assoc,div_le_div_iff₀ pos (rpow_pos_of_pos pos _)]
    calc _≤(72*(X:ℝ)^e*log X)*(X:ℝ)^(1-e) := mul_le_mul_of_nonneg_right (span_power_bound ha hb hg exp hx) (rpow_nonneg pos.le _)
         _=72*log (X:ℝ)*X := by linear_combination (72*log (X:ℝ))*recombine

#print axioms sparse_count
#print axioms sparse_density
end
end Erdos478.AnchorQuotients
