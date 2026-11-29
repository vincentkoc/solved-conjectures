import Erdos478WeightedAnchorBudget
import Erdos478PowerQuotientWindows

/-! # Exceptional prime counts for large weighted quotient scores -/
namespace Erdos478.AnchorQuotients
open Finset Real Filter Topology
open scoped Classical
noncomputable section

def spanCost (Q H : ℕ) : ℝ := 24*(Q:ℝ)^4*H^3*log (2*(Q:ℝ)*H)

def weightedBad (Q H : ℕ → ℕ) (D : ℕ → ℝ) (X : ℕ) : Finset ℕ :=
  (Nat.primesLE X).filter fun p => 1≤D p*weightedScore 1 0 p (Q p) (H p)

theorem weighted_high_count {Q H : ℕ → ℕ} {D : ℕ → ℝ} (qm : Monotone Q) (hm : Monotone H)
    (dm : Monotone D) (dn : ∀ p,0≤D p) {X : ℕ} (q : 0<Q X) (h : 0<H X) {Y : ℝ} (yp : 0<Y) :
    (((weightedBad Q H D X).filter (fun p : ℕ => Y≤p)).card:ℝ)*log Y≤D X*spanCost (Q X) (H X) := by
  let S := (weightedBad Q H D X).filter (fun p : ℕ => Y≤p)
  have nz (p Q H : ℕ) : 0≤weightedScore 1 0 p Q H := sum_nonneg (fun z _ => pairWeight_nonneg p z)
  have per (p : ℕ) (m : p∈S) : log Y≤D X*(weightedScore 1 0 p (Q X) (H X)*log p) := by
    obtain ⟨inbad,big⟩ := mem_filter.mp m
    obtain ⟨inside,bad⟩ := mem_filter.mp inbad
    obtain ⟨le,prime⟩ := Nat.mem_primesLE.mp inside
    have one := bad.trans (mul_le_mul (dm le) (weightedScore_mono (qm le) (hm le)) (nz ..) (dn X))
    have l : 0≤log (p:ℝ) := log_nonneg (Nat.one_le_cast.mpr prime.one_le)
    calc log Y≤log p := log_le_log yp big
         _≤_ := by simpa only [one_mul,mul_assoc] using mul_le_mul_of_nonneg_right one l
  change (S.card:ℝ)*log Y≤_
  calc _=∑ _p∈S,log Y := by simp
       _≤_ := (sum_le_sum per).trans (by
         rw [←mul_sum]
         exact mul_le_mul_of_nonneg_left (weighted_budget S q h) (dn X))

theorem weighted_density {Q H : ℕ → ℕ} {D : ℕ → ℝ} (qm : Monotone Q) (hm : Monotone H)
    (dm : Monotone D) (dn : ∀ p,0≤D p) (qp : ∀ᶠ X : ℕ in atTop,0<Q X) (hp : ∀ᶠ X : ℕ in atTop,0<H X)
    (growth : Tendsto (fun X : ℕ => D X*spanCost (Q X) (H X)/X) atTop (𝓝 0)) :
    Tendsto (fun X : ℕ => ((weightedBad Q H D X).card:ℝ)/X.primeCounting) atTop (𝓝 0) := by
  apply PrimeSpacing.density_zero_of_count _ growth
  filter_upwards [qp,hp,eventually_ge_atTop 2] with X q h x
  apply PrimeSpacing.count_from_high (by omega)
  exact weighted_high_count qm hm dm dn q h (sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))

def precision (g : ℝ) (p : ℕ) : ℝ := (p:ℝ)^(2*g)

theorem precision_mono {g : ℝ} (hg : 0≤g) : Monotone (precision g) :=
  fun _ _ le => rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr le) (by linarith)

theorem precision_nonneg (g : ℝ) (p : ℕ) : 0≤precision g p := rpow_nonneg (Nat.cast_nonneg _) _

theorem span_power_bound {a b g : ℝ} (ha : 0≤a) (hb : 0≤b) (hg : 0≤g) (ex : 4*a+3*b+2*g<1)
    {X : ℕ} (hx : 2≤X) :
    precision g X*spanCost (powerWindow a X) (powerWindow b X)≤72*(X:ℝ)^(4*a+3*b+2*g)*log X := by
  let Q := powerWindow a X
  let H := powerWindow b X
  have x : (2:ℝ)≤X := by exact_mod_cast hx
  have xp : (0:ℝ)<X := by linarith
  have x1 : (1:ℝ)≤X := by linarith
  have q1 : (1:ℝ)≤Q := Nat.one_le_cast.mpr (powerWindow_pos ha (by omega))
  have h1 : (1:ℝ)≤H := Nat.one_le_cast.mpr (powerWindow_pos hb (by omega))
  have qpow : (Q:ℝ)≤(X:ℝ)^a := Nat.floor_le (rpow_nonneg xp.le _)
  have hpow : (H:ℝ)≤(X:ℝ)^b := Nat.floor_le (rpow_nonneg xp.le _)
  have qx : (Q:ℝ)≤X := qpow.trans ((rpow_le_rpow_of_exponent_le x1 (show a≤1 by linarith)).trans_eq (rpow_one _))
  have hx' : (H:ℝ)≤X := hpow.trans ((rpow_le_rpow_of_exponent_le x1 (show b≤1 by linarith)).trans_eq (rpow_one _))
  have l : log (2*(Q:ℝ)*H)≤3*log X := by
    have bd : 2*(Q:ℝ)*H≤(X:ℝ)^3 := by
      calc _≤(X:ℝ)*X*X := by gcongr
           _=_ := by ring
    simpa only [log_pow,Nat.cast_ofNat] using log_le_log (by positivity) bd
  have re (s : ℝ) (n : ℕ) : ((X:ℝ)^s)^n=(X:ℝ)^(s*n) := by rw [rpow_mul xp.le,rpow_natCast]
  change (X:ℝ)^(2*g)*(24*(Q:ℝ)^4*H^3*log (2*(Q:ℝ)*H))≤_
  calc _≤(X:ℝ)^(2*g)*(24*((X:ℝ)^a)^4*((X:ℝ)^b)^3*(3*log X)) := by
         have := log_nonneg x1
         have nonneg : 0≤log (2*(Q:ℝ)*H) := log_nonneg (by nlinarith [one_le_mul_of_one_le_of_one_le q1 h1])
         gcongr
       _=_ := by
         rw [show 4*a+3*b+2*g=(a*(4:ℕ)+b*(3:ℕ))+2*g by push_cast;ring,rpow_add xp,rpow_add xp,←re a 4,←re b 3]
         ring

#print axioms weighted_high_count
#print axioms weighted_density
#print axioms span_power_bound
end
end Erdos478.AnchorQuotients
