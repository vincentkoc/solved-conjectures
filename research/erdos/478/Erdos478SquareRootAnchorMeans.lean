import Erdos478WeightedAnchorMean

/-! Bounded denominators cost one logarithm. Summing over all usable denominators costs two. -/
namespace Erdos478.AnchoredMass
open Finset Real Filter Topology MaximalWindows
noncomputable section

theorem short_of_prime_ratio {T : ℕ→ℕ} {s : ℕ→ℝ} (pos : ∀ p : ℕ,p.Prime → 0<s p)
    (small : Tendsto (fun p : ℕ => (T p:ℝ)/s p) (atTop ⊓ principal {p : ℕ | p.Prime}) (𝓝 0)) :
    ShortAtPrimes T s := by
  intro ε ep
  have ev := eventually_inf_principal.mp (small.eventually_lt_const ep)
  filter_upwards [ev] with p hp prime using ((div_lt_iff₀ (pos p prime)).mp (hp prime)).le

private theorem log_nat_mono {n m : ℕ} (b : n≤m) : log (n:ℝ)≤log m := by
  by_cases z : n=0
  · simpa only [z,Nat.cast_zero,log_zero] using log_natCast_nonneg m
  exact log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero z)) (Nat.cast_le.mpr b)

theorem bounded_denominator_mean {T : ℕ→ℕ} (q : ℕ)
    (small : Tendsto (fun p : ℕ => (T p:ℝ)/sqrt ((p:ℝ)/log p))
      (atTop ⊓ principal {p : ℕ | p.Prime}) (𝓝 0)) :
    Tendsto (fun X : ℕ => primeMean X (fun p => worstEnergy p (T p) q)) atTop (𝓝 0) := by
  let w (_ : ℕ) : ℝ := 1
  have short : ShortAtPrimes T (weightedScale w) := by
    apply short_of_prime_ratio fun p hp => weighted_pos hp.one_lt zero_lt_one
    simpa only [weightedScale,w,mul_one] using small
  apply weighted_mean (D:=fun _ => q) (K:=1+log q) short (by linarith only [log_natCast_nonneg q])
    (fun _ _ => zero_lt_one) (Eventually.of_forall fun _ => le_rfl)
    (Eventually.of_forall fun _ _ _ => by dsimp only [w];norm_num)
    (Eventually.of_forall fun _ _ _ => le_rfl)
  apply Eventually.of_forall
  intro X
  dsimp only [w];rw [mul_one]
  exact add_le_add le_rfl (log_nat_mono (min_le_right (highBudget T X) q))

theorem all_denominators_mean {T : ℕ→ℕ}
    (small : Tendsto (fun p : ℕ => (T p:ℝ)/(sqrt p/log p))
      (atTop ⊓ principal {p : ℕ | p.Prime}) (𝓝 0)) :
    Tendsto (fun X : ℕ => primeMean X (fun p => worstEnergy p (T p) (T p))) atTop (𝓝 0) := by
  let w (n : ℕ) := log (n:ℝ)
  have pos (p : ℕ) (hp : p.Prime) : 0<w p := log_pos (Nat.one_lt_cast.mpr hp.one_lt)
  have short : ShortAtPrimes T (weightedScale w) := by
    apply short_of_prime_ratio (fun p hp => weighted_pos hp.one_lt (pos p hp))
    apply small.congr'
    apply eventually_inf_principal.mpr
    exact Eventually.of_forall fun p hp => by
      change (T p:ℝ)/(sqrt p/log p)=(T p:ℝ)/weightedScale w p
      rw [weightedScale,sqrt_div (Nat.cast_nonneg p),show log (p:ℝ)*w p=(log (p:ℝ))^2 by rw [pow_two],sqrt_sq (pos p hp).le]
  have logs : Tendsto w atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have unit := logs.eventually_ge_atTop 1
  have comp : ∀ᶠ X : ℕ in atTop,∀ p∈highPrimes X,w X≤2*w p := by
    filter_upwards [eventually_ge_atTop 2] with X hx
    intro p hp
    have xp : (0:ℝ)<X := Nat.cast_pos.mpr (by omega)
    have ll := log_le_log (sqrt_pos.mpr xp) (mem_filter.mp hp).2
    rw [log_sqrt xp.le] at ll
    dsimp only [w];linarith only [ll]
  have hb : ∀ᶠ X : ℕ in atTop,∀ p∈highPrimes X,T p≤X := by
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((short 1 (by norm_num)).and unit)
    filter_upwards [eventually_ge_atTop (N^2)] with X hx
    intro p hp
    obtain ⟨mem,hi⟩ := mem_filter.mp hp
    obtain ⟨px,prime⟩ := Nat.mem_primesLE.mp mem
    have root : (N:ℝ)≤sqrt X := (le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mpr (by exact_mod_cast hx)
    obtain ⟨step,u⟩ := hN p (by exact_mod_cast root.trans hi)
    have val := step prime
    have cap := weighted_le_root (w:=w) u u
    have one : (1:ℝ)≤p := Nat.one_le_cast.mpr prime.one_le
    have realp : sqrt (p:ℝ)≤p := by nlinarith only [one,sq_sqrt (Nat.cast_nonneg (α:=ℝ) p),sq_nonneg (sqrt (p:ℝ)-1)]
    exact (Nat.cast_le.mp (by linarith only [val,cap,realp] : (T p:ℝ)≤p)).trans px
  apply weighted_mean (D:=id) (K:=2) short (by norm_num) pos unit comp hb
  filter_upwards [unit] with X l
  have logBound := log_nat_mono (min_le_right (highBudget T X) X)
  dsimp only [id,w] at *
  linarith only [l,logBound]

#print axioms short_of_prime_ratio
#print axioms bounded_denominator_mean
#print axioms all_denominators_mean
end
end Erdos478.AnchoredMass
