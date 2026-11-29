import Erdos478EndPrimeCount
import Erdos478PowerStartHeights

/-! # Polynomially sparse exceptions to the joint end image -/
namespace Erdos478.EndWindows
open Finset Real Filter Topology RationalStarts
open scoped Classical
noncomputable section

def powerWeight (b : ℝ) (p : ℕ) : ℝ := (p:ℝ)^b

theorem cut_mono {u : ℝ} (hu : 0≤u) : Monotone (powerCut u) :=
  fun _ _ h => Nat.floor_mono (rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr h) hu)

theorem cost_power {u b : ℝ} (hu : 0≤u) (uu : u≤1) {X : ℕ} (hx : 2≤X) :
    cost (powerCut u) (powerWeight b) X≤16*(X:ℝ)^(2*u+b)*log X := by
  let N := powerCut u X
  have x : (2:ℝ)≤X := by exact_mod_cast hx
  have xp : (0:ℝ)<X := by linarith
  have nb : (N:ℝ)≤(X:ℝ)^u := Nat.floor_le (rpow_nonneg xp.le _)
  have leX : (N:ℝ)≤X := nb.trans ((rpow_le_rpow_of_exponent_le (by linarith) uu).trans_eq (rpow_one _))
  have one : (1:ℕ)≤N := Nat.le_floor (by simpa only [Nat.cast_one] using one_le_rpow (show (1:ℝ)≤X by linarith) hu)
  have np : (0:ℝ)<N := by exact_mod_cast one
  have lg := log_le_log (by positivity : 0<2*(N:ℝ))
    (show 2*(N:ℝ)≤(X:ℝ)^2 by nlinarith only [leX,mul_le_mul_of_nonneg_right x xp.le])
  rw [log_pow] at lg
  have q := pow_le_pow_left₀ np.le nb 2
  have h1 : (1:ℝ)≤N := by exact_mod_cast one
  have poslog : 0≤log (2*(N:ℝ)) := log_nonneg (by linarith)
  have size := mul_le_mul q lg poslog (sq_nonneg _)
  have scale := mul_le_mul_of_nonneg_left size (rpow_nonneg xp.le b)
  have identity : (X:ℝ)^(2*u+b)=((X:ℝ)^u)^2*(X:ℝ)^b := by
    rw [rpow_add xp,mul_comm 2 u,rpow_mul xp.le,rpow_two]
  change (X:ℝ)^b*(8*(N:ℝ)^2*log (2*(N:ℝ)))≤_
  rw [identity]
  norm_num only [Nat.cast_ofNat] at scale
  linarith only [scale]

/-- Counting the low primes trivially below X^(2u+b) cancels the only logarithm
in the high-prime budget. The estimate works at each cutoff X≥2. -/
theorem power_count_bound {u b : ℝ} (hu : 0≤u) (uu : u≤1) (hb : 0≤b) (ha : 0<2*u+b)
    {X : ℕ} (hx : 2≤X) :
    ((exceptions (powerCut u) (powerWeight b) X).card:ℝ)≤
      (2+16/(2*u+b))*(X:ℝ)^(2*u+b) := by
  let E := exceptions (powerCut u) (powerWeight b) X
  let a := 2*u+b
  let Y := (X:ℝ)^a
  let Q := E.filter fun p : ℕ => Y≤p
  have xx : (1:ℝ)<X := by exact_mod_cast (show 1<X by omega)
  have xp := zero_lt_one.trans xx
  have yp : 0<Y := rpow_pos_of_pos xp _
  have one : 1≤Y := one_le_rpow xx.le ha.le
  have positive : (1:ℕ)≤powerCut u X := Nat.le_floor (by simpa only [Nat.cast_one] using one_le_rpow xx.le hu)
  have mon : Monotone (powerWeight b) := fun _ _ le => rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr le) hb
  have high := (high_count (cut_mono hu) mon (fun p => rpow_nonneg (Nat.cast_nonneg p) b) positive yp).trans
    (cost_power hu uu hx)
  change (Q.card:ℝ)*log ((X:ℝ)^a)≤16*Y*log X at high
  rw [log_rpow xp] at high
  have hi : (Q.card:ℝ)*a≤16*Y := (mul_le_mul_iff_left₀ (log_pos xx)).mp (by linarith only [high])
  have cap : (Q.card:ℝ)≤16/a*Y := by
    rw [div_mul_eq_mul_div,le_div_iff₀ ha]
    exact hi
  have cover : E⊆range (⌊Y⌋₊+1)∪Q := by
    intro p hp
    by_cases h : Y≤p
    · exact mem_union_right _ (mem_filter.mpr ⟨hp,h⟩)
    · exact mem_union_left _ (mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (le_of_not_ge h))))
  have sz := (card_le_card cover).trans (card_union_le ..)
  rw [card_range] at sz
  have bound : (E.card:ℝ)≤(⌊Y⌋₊:ℝ)+1+Q.card := by exact_mod_cast sz
  change (E.card:ℝ)≤(2+16/a)*Y
  linarith only [bound,Nat.floor_le yp.le,one,cap]

theorem power_sparse {u b r : ℝ} (hu : 0≤u) (uu : u≤1) (hb : 0≤b)
    (ha : 0<2*u+b) (ar : 2*u+b<r) :
    ∀ᶠ X : ℕ in atTop, ((exceptions (powerCut u) (powerWeight b) X).card:ℝ)≤(X:ℝ)^r/2 := by
  have grow := (tendsto_rpow_atTop (sub_pos.mpr ar)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 2,grow.eventually_ge_atTop (2*(2+16/(2*u+b)))] with X hx ht
  have xp : (0:ℝ)<X := by exact_mod_cast (by omega : 0<X)
  apply (power_count_bound hu uu hb ha hx).trans
  have h := mul_le_mul_of_nonneg_right ht (rpow_nonneg xp.le (2*u+b))
  change 2*(2+16/(2*u+b))*(X:ℝ)^(2*u+b)≤(X:ℝ)^(r-(2*u+b))*(X:ℝ)^(2*u+b) at h
  rw [←rpow_add xp,sub_add_cancel] at h
  linarith only [h]

#print axioms cut_mono
#print axioms power_count_bound
#print axioms power_sparse
end
end Erdos478.EndWindows
