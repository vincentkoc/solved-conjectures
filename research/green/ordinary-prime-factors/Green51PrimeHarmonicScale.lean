import Green51PrimeSampleScales

/-! # Elementary comparison of reciprocal prime mass with the iterated logarithm -/

open scoped Pointwise

namespace Green51OrdinaryPrimeSpectra

open Finset Real Filter Green51PrimeTupleSpectra
open scoped Classical Topology BigOperators

def tower (n : ℕ) := 2^(2^n)

theorem tower_mass (n : ℕ) : mass (tower n) ≤ mass 2 + 4*n := by
  induction n with
  | zero => simp [tower]
  | succ n ih =>
    have eq : tower (n+1)=(tower n)^2 := by unfold tower; rw [pow_succ, pow_mul]
    have two : 2 ≤ tower n := by
      unfold tower
      simpa using Nat.pow_le_pow_right (by decide : 0<2) (Nat.one_le_pow _ _ (by decide : 0<2) : 1≤2^n)
    have h := power_mass (e:=2) two eq.le
    push_cast at h ⊢
    linarith

theorem tower_log_log (n : ℕ) :
    log (log (tower n)) = (n:ℝ)*log 2 + log (log 2) := by
  have ln : 0<log (2:ℝ) := log_pos (by norm_num)
  simp only [tower,Nat.cast_pow,Nat.cast_ofNat,log_pow]
  rw [log_mul (by positivity) ln.ne',log_pow]

theorem log_log_lower {X : ℕ} (two : 2 ≤ X) : log (log X) ≤ mass X+2 := by
  have t := Arxiv.«2211.10788».DivisorWindows.log_log_le_prime_weight (show 1≤X by omega)
  have cp := log_le_log (log_pos (by exact_mod_cast (show 1<X by omega) : (1:ℝ)<X))
    (log_le_log (by exact_mod_cast (show 0<X by omega)) (by linarith : (X:ℝ)≤X+1))
  have sumle : (∑ p ∈ (X+1).primesBelow, 1/((p:ℝ)+1)) ≤ mass X := by
    change _ ≤ ∑ p ∈ X.primesLE, (p:ℝ)⁻¹
    change (∑ p ∈ X.primesLE, 1/((p:ℝ)+1)) ≤ _
    apply sum_le_sum
    intro p h
    have pos : (0:ℝ)<p := by exact_mod_cast (Nat.mem_primesLE.mp h).2.pos
    rw [←one_div (p:ℝ)]
    exact one_div_le_one_div_of_le pos (by linarith)
  push_cast at t
  linarith

theorem log_log_upper {X : ℕ} (two : 2≤X) :
    mass X ≤ mass 2+4+4*(log (log X)-log (log 2))/log 2 := by
  let b := Nat.log 2 X
  let m := Nat.log 2 b
  have bp : 1≤b := (Nat.le_log_iff_pow_le (by decide : 1<2) (by omega : X≠0)).mpr (by simpa using two)
  have low : tower m ≤ X := by
    have e : 2^m≤b := Nat.pow_log_le_self 2 (by omega : b≠0)
    exact (Nat.pow_le_pow_right (by decide : 0<2) e).trans (Nat.pow_log_le_self 2 (by omega))
  have hi : X ≤ (tower m)^2 := by
    have large : b < 2^(m+1) := Nat.lt_pow_succ_log_self (by decide : 1<2) b
    have z : X<2^(b+1) := Nat.lt_pow_succ_log_self (by decide : 1<2) X
    have pow := Nat.pow_le_pow_right (by decide : 0<2) (Nat.succ_le_of_lt large)
    rw [pow_succ (2:ℕ) m,pow_mul] at pow
    exact z.le.trans pow
  have first : 2≤tower m := by
    unfold tower
    simpa using (Nat.pow_le_pow_right (by decide : 0<2) (Nat.one_le_pow _ _ (by decide : 0<2) : 1≤2^m))
  have h := power_mass first hi
  have ln : 0<log (2:ℝ) := log_pos (by norm_num)
  have xz : (1:ℝ)<tower m := by exact_mod_cast (show 1<tower m by omega)
  have u := log_le_log (log_pos xz) (log_le_log (by linarith : (0:ℝ)<tower m) (by exact_mod_cast low : (tower m:ℝ)≤X))
  rw [tower_log_log] at u
  have y := (le_div_iff₀ ln).mpr (show (m:ℝ)*log 2≤log (log X)-log (log 2) by linarith)
  have t := tower_mass m
  norm_num at h
  rw [mul_div_assoc]
  linarith

theorem log_log_comparison : ∃ a b : ℝ, 0<a ∧ 0<b ∧ ∀ᶠ X : ℕ in atTop,
    a*log (log X) ≤ mass X ∧ mass X ≤ b*log (log X) := by
  let L := log (2:ℝ)
  have lp : 0<L := log_pos (by norm_num)
  refine ⟨1/2,1+4/L,by norm_num,by positivity,?_⟩
  have lim := tendsto_log_atTop.comp (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  filter_upwards [lim.eventually (eventually_ge_atTop (max 4 (mass 2+4-4*log L/L))),eventually_ge_atTop 2] with X big two
  have a := log_log_lower two
  have b := log_log_upper two
  change max 4 (mass 2+4-4*log L/L) ≤ log (log X) at big
  have lb := (le_max_left ..).trans big
  have rb := (le_max_right ..).trans big
  constructor
  · linarith
  · change mass X ≤ mass 2+4+4*(log (log X)-log L)/L at b
    calc
      _ ≤ _ := b
      _ = (mass 2+4-4*log L/L) + (4/L)*log (log X) := by ring
      _ ≤ log (log X) + (4/L)*log (log X) := add_le_add_left rb _
      _ = _ := by ring

end Green51OrdinaryPrimeSpectra

#print axioms Green51OrdinaryPrimeSpectra.tower
#print axioms Green51OrdinaryPrimeSpectra.tower_mass
#print axioms Green51OrdinaryPrimeSpectra.tower_log_log
#print axioms Green51OrdinaryPrimeSpectra.log_log_lower
#print axioms Green51OrdinaryPrimeSpectra.log_log_upper
#print axioms Green51OrdinaryPrimeSpectra.log_log_comparison
