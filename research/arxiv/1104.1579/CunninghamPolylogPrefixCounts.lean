import CunninghamMovingOrderSieve
import CunninghamPolylogSieveMass

/-! A power-saving count of seeds supporting a polylogarithmically long prime prefix. -/

namespace CunninghamChain.CyclicSieve

open Finset Filter Real Topology

private lemma lower_order_costs {B δ e : ℝ} (d1 : δ < 1) (de : δ < e) :
    ∀ᶠ x : ℝ in atTop, (radius B (log x):ℝ)+1 ≤ x^(1-δ)/2 ∧
      6*(1+log x) ≤ x^(e-δ)/2 := by
  have H := (isLittleO_log_rpow_rpow_atTop (2*B) (sub_pos.mpr d1)).bound (by norm_num : (0:ℝ)<1/64)
  have L := (isLittleO_log_rpow_atTop (sub_pos.mpr de)).bound (by norm_num : (0:ℝ)<1/24)
  filter_upwards [H,L,tendsto_log_atTop.eventually_ge_atTop 1,
    (tendsto_rpow_atTop (sub_pos.mpr d1)).eventually_ge_atTop 4,eventually_gt_atTop 0]
    with x H L xl xp pos
  have lpos : 0≤log x := by linarith
  simp only [Real.norm_eq_abs,abs_of_nonneg (rpow_nonneg lpos _),
    abs_of_nonneg (rpow_nonneg pos.le _),abs_of_nonneg lpos] at H L
  have small : (sites B (log x):ℝ) ≤ (log x)^B := Nat.floor_le (rpow_nonneg lpos _)
  have sqsmall := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) _) small 2
  have scale : ((log x)^B)^2 = (log x)^(2*B) := by
    rw [show 2*B=B*(2:ℕ) by push_cast; ring,rpow_mul lpos,rpow_natCast]
  rw [scale] at sqsmall
  constructor
  · simp only [radius,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
    nlinarith only [sqsmall,H,xp]
  · linarith

private lemma longer_prefix (b : Bool) (x : ℝ) {k l : ℕ} (le : k≤l) :
    primePrefixSeedCount b l x ≤ primePrefixSeedCount b k x := by
  classical
  apply card_le_card
  intro p hp
  obtain ⟨mem,terms⟩ := mem_filter.mp hp
  exact mem_filter.mpr ⟨mem,fun i hi => terms i (hi.trans_le le)⟩

private lemma exact_prefix (b : Bool) (l : ℕ) (x : ℝ) :
    exactChainCount (if b then IsFirstKindChainOfLength else IsSecondKindChainOfLength) l x ≤
      primePrefixSeedCount b l x := by
  classical
  apply card_le_card
  intro p hp
  apply mem_filter.mpr
  cases b <;> exact ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.2.1⟩

/-- For either recurrence, at most (N+1)^(1−δ) seeds have a prime prefix of
length floor(log(N+1)^B) or more, for every δ < (B−1)/(4B), B>1.
The same bound holds with the canonical exact termination requirement. -/
theorem polylog_prefix_power_saving {B δ : ℝ} (hb : 1<B) (hd : 0<δ)
    (cut : δ < (B-1)/(4*B)) :
    ∀ᶠ N : ℕ in atTop, ∀ (b : Bool) (l : ℕ), ⌊(log ((N:ℝ)+1))^B⌋₊ ≤ l →
      (primePrefixSeedCount b l N : ℝ) ≤ ((N:ℝ)+1)^(1-δ) ∧
      (exactChainCount (if b then IsFirstKindChainOfLength else IsSecondKindChainOfLength) l N : ℝ) ≤
        ((N:ℝ)+1)^(1-δ) := by
  obtain ⟨e,de,ec⟩ := exists_between cut
  have bp : 0<B := by linarith
  have d1 : δ<1 := cut.trans ((div_lt_one (by positivity)).mpr (by linarith))
  let x (N : ℕ) : ℝ := N+1
  have top : Tendsto x atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have logs := tendsto_log_atTop.comp top
  filter_upwards [logs.eventually (polylog_sieve_parameters hb (hd.trans de) ec),
    ((sites_atTop bp).comp logs).eventually moving_order_bound,
    top.eventually (lower_order_costs (B:=B) d1 de)] with N params sieve costs
  intro b l hl
  let k := sites B (log (x N))
  let Z := radius B (log (x N))
  let r := depth B (log (x N))
  let W := (k:ℝ)*log 2/(32*r*log Z)
  let P := primePrefixSeedCount b k N
  let D := P-(Z+1)
  have xp : 0 < x N := by dsimp [x]; positivity
  obtain ⟨rp,wge,level,amp⟩ := params
  change (((Z^r)^2:ℕ):ℝ) ≤ exp (log (x N)) at level
  change exp (e*log (x N)) ≤ W^r at amp
  have lev : (Z^r)^2 ≤ N+1 := by
    rw [exp_log xp] at level
    change (((Z^r)^2:ℕ):ℝ) ≤ (N:ℝ)+1 at level
    exact_mod_cast level
  have H := sieve b r N rp wge lev
  change (D:ℝ)*W^r ≤ 6*x N*(1+log (x N)) at H
  have gain : (x N)^e ≤ W^r := by
    rw [rpow_def_of_pos xp]; simpa only [mul_comm e] using amp
  have main : (D:ℝ) ≤ (x N)^(1-δ)/2 := by
    apply le_of_mul_le_mul_right (a:=(x N)^e) _ (rpow_pos_of_pos xp _)
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_left gain (Nat.cast_nonneg D)
      _ ≤ _ := H
      _ ≤ x N*((x N)^(e-δ)/2) := by
        linarith only [mul_le_mul_of_nonneg_left costs.2 xp.le]
      _ = _ := by
        have left : x N*(x N)^(e-δ) = (x N)^(1+(e-δ)) := by rw [rpow_add xp,rpow_one]
        have right : (x N)^(1-δ)*(x N)^e = (x N)^((1-δ)+e) := (rpow_add xp _ _).symm
        have he : 1+(e-δ)=(1-δ)+e := by ring
        linarith only [left,right,congrArg ((x N)^·) he]
  have nle : P ≤ D+(Z+1) := by dsimp [D]; omega
  have real : (P:ℝ) ≤ D+((Z:ℝ)+1) := by exact_mod_cast nle
  have high := longer_prefix b N (show k≤l from hl)
  have all : (primePrefixSeedCount b l N:ℝ) ≤ (x N)^(1-δ) := by
    have h : (primePrefixSeedCount b l N:ℝ) ≤ P := by exact_mod_cast high
    have hz : (Z:ℝ)+1 ≤ (x N)^(1-δ)/2 := costs.1
    linarith
  exact ⟨all,(show (exactChainCount _ l N:ℝ)≤primePrefixSeedCount b l N by
    exact_mod_cast exact_prefix b l N).trans all⟩

end CunninghamChain.CyclicSieve

#print axioms CunninghamChain.CyclicSieve.polylog_prefix_power_saving
