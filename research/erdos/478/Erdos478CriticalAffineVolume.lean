import Erdos478AffineBoxPrimeWeight
import Erdos478CriticalErasureQuantiles

/-! A critical coefficient volume for bounded affine obstructions of arbitrary dimension. -/
namespace Erdos478.AffineEndpointSets
open Finset Real Filter Topology PrimeSpacing CriticalErasures
open scoped Classical
noncomputable section

def criticalEvent {s : ℕ} (P : Form s) (δ : ℝ) (p : ℕ) : Prop :=
  ∃ H,H^s≤width δ p ∧ Exceptional P p H

private def largest (s M : ℕ) := Nat.findGreatest (fun h => h^s≤M) M

private theorem largest_fits {s : ℕ} (sp : 0<s) (M : ℕ) : (largest s M)^s≤M :=
  Nat.findGreatest_spec (P:=fun h => h^s≤M) (Nat.zero_le M) (by simpa only [zero_pow sp.ne'] using Nat.zero_le M)

private theorem increase {s p h H : ℕ} {P : Form s} (le : h≤H) (ex : Exceptional P p h) :
    Exceptional P p H := by
  obtain ⟨a,short,nz,dv⟩ := ex
  exact ⟨a,fun i => (short i).trans le,nz,dv⟩

private theorem budget_increasing (K : ℕ) {S T : ℕ} (h : S≤T) : budget K S≤budget K T := by
  unfold budget
  have hr : (S:ℝ)≤T := by exact_mod_cast h
  have ls : 1≤(S:ℝ)+K+2 := by exact_mod_cast (show 1≤S+K+2 by omega)
  have ls' : 0<(S:ℝ)+K+2 := by positivity
  exact mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [hr]) (by positivity))
    (Real.log_le_log ls' (by linarith only [hr])) (Real.log_nonneg ls) (by positivity)

theorem count_obstructed {s : ℕ} {P : Form s} (sp : 0<s) (good : Regular P) :
    ∃ K : ℕ, ∀ X,1<X → ∀ δ : ℝ,0≤δ →
      (((Nat.primesLE X).filter (fun p => criticalEvent P δ p)).card:ℝ)*log X ≤
        (sqrt X+1)*log X+2*budget K (⌊2*δ*(X:ℝ)/log X⌋₊+K) := by
  obtain ⟨K,weights⟩ := coefficient_weight sp good
  refine ⟨K,?_⟩
  intro X hx δ hδ
  let E := (Nat.primesLE X).filter fun p => criticalEvent P δ p
  let U := E.filter fun p : ℕ => sqrt (X:ℝ)≤p
  let M := ⌊2*δ*(X:ℝ)/log X⌋₊
  have x : (1:ℝ)<X := by exact_mod_cast hx
  have pos : 0<(X:ℝ) := by linarith
  have ll := log_pos x
  have facts (p : ℕ) (hp : p∈U) : p.Prime ∧ Exceptional P p (largest s M) := by
    obtain ⟨he,high⟩ := mem_filter.mp hp
    obtain ⟨hpr,bad⟩ := mem_filter.mp he
    obtain ⟨px,pr⟩ := Nat.mem_primesLE.mp hpr
    have logs := Real.log_le_log (sqrt_pos.mpr pos) high
    rw [log_sqrt pos.le] at logs
    have numerator : δ*(p:ℝ)≤δ*X := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr px) hδ
    have rat : δ*(p:ℝ)/log p≤2*δ*X/log X := by
      calc
        _≤δ*X/(log X/2) := div_le_div₀ (by positivity) numerator (by linarith) logs
        _=_ := by ring
    obtain ⟨h,small,ex⟩ := bad
    have volume : h^s≤M := small.trans (Nat.floor_mono rat)
    exact ⟨pr,increase (Nat.le_findGreatest ((Nat.le_self_pow sp.ne' h).trans volume) volume) ex⟩
  apply count_from_high hx E
  have bound := weights (largest s M) U facts
  have low := sum_le_sum (fun p (hp : p∈U) =>
    Real.log_le_log (sqrt_pos.mpr pos) (mem_filter.mp hp).2)
  rw [sum_const,nsmul_eq_mul] at low
  exact (low.trans bound).trans (budget_increasing _ ((largest_fits sp M).trans (Nat.le_add_right ..)))

theorem obstruction_quantile {s : ℕ} {P : Form s} (sp : 0<s) (good : Regular P) {ε : ℝ} (ep : 0<ε) :
    ∃ δ : ℝ, 0<δ ∧ δ≤1 ∧ ∀ᶠ X : ℕ in atTop,
      primeFraction X (fun p => criticalEvent P δ p)<ε := by
  obtain ⟨K,count⟩ := count_obstructed sp good
  let c := log 2
  have cp : 0<c := log_pos (by norm_num)
  let δ := min 1 (ε*c/(32*((K:ℝ)^4+1)))
  have dp : 0<δ := lt_min (by norm_num) (by positivity)
  have prod := (le_div_iff₀ (by positivity : 0<32*((K:ℝ)^4+1))).mp (min_le_right 1 (ε*c/(32*((K:ℝ)^4+1))))
  change δ*(32*((K:ℝ)^4+1))≤ε*c at prod
  have coeff : 8*(K:ℝ)^4*δ<ε*c/2 := by nlinarith [mul_pos ep cp]
  have lx : Tendsto (fun X : ℕ => log X/X) atTop (𝓝 0) := by
    simpa only [Function.comp_def,id_eq] using Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R:=ℝ))
  have err := (normalized_remainder K).add (lx.const_mul (2*ε))
  rw [mul_zero,add_zero] at err
  refine ⟨δ,dp,min_le_left ..,?_⟩
  filter_upwards [err.eventually_lt_const (by positivity : 0<ε*c/2),
    eventually_ge_atTop (2*K+2),(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2,
    Nat.tendsto_primeCounting.eventually_gt_atTop 0] with X rem large logs pc
  have xx : (1:ℝ)<X := by exact_mod_cast (by omega : 1<X)
  have pos : (0:ℝ)<X := by linarith
  have ll := log_pos xx
  have bud := critical_budget dp.le (min_le_left ..) large logs
  have cnt := count X (by omega) δ dp.le
  let B := ((Nat.primesLE X).filter (fun p => criticalEvent P δ p)).card
  have cap : (B:ℝ)*log X ≤ (sqrt X+1+4*((K:ℝ)+1)*K^4)*log X+(8*(K:ℝ)^4*δ)*X := by
    dsimp [B];linarith only [cnt,bud]
  change (sqrt X+1+4*((K:ℝ)+1)*K^4)*log X/X + 2*ε*(log X/X)<ε*c/2 at rem
  rw [←mul_div_assoc,←add_div,div_lt_iff₀ pos] at rem
  have small := mul_lt_mul_of_pos_right coeff pos
  have cmp : log ((X:ℝ)+1)≤2*log X := by
    have two : (2:ℝ)≤X := by exact_mod_cast (by omega : 2≤X)
    have sq : (X:ℝ)+1≤(X:ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr two) pos.le]
    simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log (by positivity) sq
  have cheb := (div_le_iff₀ ll).mp (Chebyshev.pi_ge X)
  change (B:ℝ)/X.primeCounting<ε
  apply (div_lt_iff₀ (Nat.cast_pos.mpr pc)).mpr
  apply (mul_lt_mul_iff_left₀ ll).mp
  dsimp [c] at rem small
  nlinarith only [cap,rem,small,mul_le_mul_of_nonneg_left cmp ep.le,mul_le_mul_of_nonneg_left cheb ep.le]


#print axioms count_obstructed
#print axioms obstruction_quantile
end
end Erdos478.AffineEndpointSets
