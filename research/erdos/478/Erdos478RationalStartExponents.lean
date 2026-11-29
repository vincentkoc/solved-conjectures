import Erdos478RationalWindowLaw

/-! # Exponents for the shortest rational lift and the initial injective interval -/
namespace Erdos478.RationalStarts
open Finset Real Filter Topology PrimeSpacing
noncomputable section

private theorem absorb_log (c : ℝ) {d C : ℝ} (hd : 0<d) (hC : 0<C) :
    ∀ᶠ p : ℕ in atTop, C*(log p)^c≤(p:ℝ)^d := by
  have lim := (isLittleO_log_rpow_rpow_atTop c hd).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [eventually_ge_atTop 2,lim.eventually_lt_const (one_div_pos.mpr hC)] with p hp lt
  change (log (p:ℝ))^c/(p:ℝ)^d<1/C at lt
  have pos : (0:ℝ)<p := by exact_mod_cast (by omega : 0<p)
  have le := (div_lt_div_iff₀ (rpow_pos_of_pos pos _) hC).mp lt
  linarith only [le]

/-- For every fixed gap cutoff and every exponent below one half, all lifts
eventually exceed that power on the good primes. -/
theorem fixed_gap_height_power (K : ℕ) (c u : ℝ) (exponent : 2*u<1) :
    ∀ᶠ p : ℕ in atTop, p.Prime → LargeHeights c p → ∀ i k : ℕ, Collision p i k → k≤K →
      ∀ (a : ℤ) (b : ℕ), 0<b → (a:ZMod p)=(b:ZMod p)*i → (p:ℝ)^u<(max a.natAbs b:ℕ) := by
  have small := absorb_log c (sub_pos.mpr exponent) (by positivity : 0<2*((K:ℝ)+1)^2)
  filter_upwards [small] with p cut
  intro hp large i k hit kl a b hb lift
  let M := max a.natAbs b
  have raw := (square_height_barriers hp large hit).1 a b hb lift
  change (p:ℝ)<(((M+1)*M*k^2:ℕ):ℝ)*(log p)^c at raw
  push_cast at raw
  have one : (1:ℝ)≤M := by exact_mod_cast (show 1≤M from hb.trans_le (le_max_right ..))
  have pos : (0:ℝ)<p := Nat.cast_pos.mpr hp.pos
  have kk : (k:ℝ)≤K+1 := by
    have kk₀ : (k:ℝ)≤K := by exact_mod_cast kl
    linarith
  have poly : ((M:ℝ)+1)*M*k^2≤(M:ℝ)^2*(2*((K:ℝ)+1)^2) := by
    calc
      _≤(2*(M:ℝ)*M)*((K:ℝ)+1)^2 := mul_le_mul
        (mul_le_mul_of_nonneg_right (by linarith : (M:ℝ)+1≤2*M) (by positivity))
        (pow_le_pow_left₀ (Nat.cast_nonneg _) kk 2) (by positivity) (by positivity)
      _=_ := by ring
  by_contra! bad
  change (M:ℝ)≤(p:ℝ)^u at bad
  apply raw.not_ge
  calc
    _ ≤ ((M:ℝ)^2*(2*((K:ℝ)+1)^2))*(log p)^c :=
      mul_le_mul_of_nonneg_right poly (rpow_nonneg (log_nonneg (Nat.one_le_cast.mpr hp.one_le)) c)
    _ = (M:ℝ)^2*((2*((K:ℝ)+1)^2)*(log p)^c) := by ring
    _ ≤ ((p:ℝ)^u)^2*(p:ℝ)^(1-2*u) := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) bad 2)
      cut (by positivity) (by positivity)
    _ = _ := by
      rw [←rpow_mul_natCast pos.le,←rpow_add pos]
      convert! rpow_one (p:ℝ) using 2
      push_cast
      ring

/-- At every exponent below one third the good primes eventually have a
literal injective prefix throughout that range. -/
theorem prefix_power (c u : ℝ) (exponent : 3*u<1) :
    ∀ᶠ p : ℕ in atTop, p.Prime → FullAnchorImages c p → ∀ H : ℕ, 1+H<p → (H:ℝ)≤(p:ℝ)^u →
      ((Icc 1 (1+H)).image (fun i => i.factorial%p)).card=H+1 := by
  filter_upwards [absorb_log c (sub_pos.mpr exponent) (by norm_num : (0:ℝ)<3)] with p cut
  intro hp full H top len
  rcases Nat.eq_zero_or_pos H with rfl|hH
  · simp
  apply prefix_image hp full hH top
  have pos : (0:ℝ)<p := Nat.cast_pos.mpr hp.pos
  calc
    _ = (H:ℝ)^3*(3*(log p)^c) := by ring
    _ ≤ ((p:ℝ)^u)^3*(p:ℝ)^(1-3*u) := mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) len 3)
      cut (by positivity) (by positivity)
    _ = _ := by rw [←rpow_mul_natCast pos.le,←rpow_add pos];convert! rpow_one (p:ℝ) using 2;push_cast;ring

#print axioms fixed_gap_height_power
#print axioms prefix_power
end
end Erdos478.RationalStarts
