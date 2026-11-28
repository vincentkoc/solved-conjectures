import Erdos478JointSpacingWindows

/-! # All short windows on a density-one set of primes -/
namespace Erdos478.PrimeSpacing
open Finset Real Filter Topology LocalSpacing
open scoped Classical
noncomputable section

theorem le_span_iff {p H : ℕ} (hp : p.Prime) (c : ℝ) :
    H≤spacingSpan c p ↔ (H:ℝ)^5*(log p)^c≤p := by
  have lp := Real.log_pos (Nat.one_lt_cast.mpr hp.one_lt)
  have pos := rpow_pos_of_pos lp c
  rw [spacingSpan,Nat.le_nthRoot_iff (by decide),logCut,Nat.le_floor_iff
    (div_nonneg (Nat.cast_nonneg _) pos.le),Nat.cast_pow,le_div_iff₀ pos]

def ExactWindows (c : ℝ) (p : ℕ) : Prop :=
  ∀ a H : ℕ, 1≤a → a+H<p → (H:ℝ)^5*(log p)^c≤p →
    (windowValues p a H).card=if _ : hasRepetition p a H then H else H+1

/-- For a density-one set of primes the exact image formula holds simultaneously
for every positive starting index and every span H with H^5 (log p)^c ≤ p. -/
theorem exact_windows_density_one {c : ℝ} (hc : 3<c) :
    Tendsto (fun X => primeFraction X (ExactWindows c)) atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (all_pairs_density_one hc) tendsto_const_nhds
  · apply Eventually.of_forall
    intro X
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro p hp
    obtain ⟨hin,hs⟩ := mem_filter.mp hp
    have prime := (Nat.mem_primesLE.mp hin).2
    exact mem_filter.mpr ⟨hin,fun _ _ ha hi hc => all_windows_exact prime hs ha hi ((le_span_iff prime c).mpr hc)⟩
  · filter_upwards [Nat.tendsto_primeCounting.eventually_gt_atTop 0] with X hx
    rw [primeFraction,div_le_iff₀ (Nat.cast_pos.mpr hx),one_mul]
    exact_mod_cast (card_filter_le ..).trans_eq (Nat.primesLE_card_eq_primeCounting X)

/-- The explicit fifth-root span eventually includes every strictly smaller power. -/
theorem subcritical_spans {a : ℝ} (ha : 5*a<1) (c : ℝ) :
    ∀ᶠ p : ℕ in atTop, p.Prime → ⌊(p:ℝ)^a⌋₊≤spacingSpan c p := by
  have decay := ((isLittleO_log_rpow_rpow_atTop c (by linarith : 0<1-5*a)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R:=ℝ))).bound (show (0:ℝ)<1 by norm_num)
  filter_upwards [decay,eventually_ge_atTop 2] with p d h prime
  have x : (0:ℝ)<p := by exact_mod_cast (by omega : 0<p)
  have lp := Real.log_pos (Nat.one_lt_cast.mpr prime.one_lt)
  have L := rpow_pos_of_pos lp c
  have lim : (log p)^c≤(p:ℝ)^(1-5*a) := by
    simpa only [Function.comp_apply,Real.norm_eq_abs,abs_of_pos L,abs_of_pos (rpow_pos_of_pos x _),one_mul] using d
  apply (le_span_iff prime c).mpr
  calc
    _≤((p:ℝ)^a)^5*(p:ℝ)^(1-5*a) := mul_le_mul
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (rpow_pos_of_pos x a).le) 5) lim L.le (by positivity)
    _=p := by
      rw [← Real.rpow_mul_natCast x.le,← Real.rpow_add x]
      norm_num [show a*5+(1-5*a)=1 by ring]

#print axioms le_span_iff
#print axioms ExactWindows
#print axioms exact_windows_density_one
#print axioms subcritical_spans
end
end Erdos478.PrimeSpacing
