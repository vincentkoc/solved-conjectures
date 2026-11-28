import Erdos478WindowEnergyValuation
import Erdos478MomentPrimeDensity
import Erdos478PowerMomentExceptions

/-! # Simultaneous second moments at all positive starting indices -/
namespace Erdos478.PrimeSpacing
open Real Filter Topology Finset WindowAverage
open scoped Classical
noncomputable section

theorem normalized_energy {p a H : ℕ} (hp : p.Prime) (ha : 1≤a) (endpt : a+H<p) :
    (((pairEnergy p a H).choose 2:ℕ):ℝ) ≤ (H:ℝ)^5*binSum p p := by
  rcases eq_or_ne H 0 with rfl|hn
  · simp [pairEnergy]
  let h := 2^(Nat.log 2 H)
  have lo : h≤H := Nat.pow_log_le_self 2 hn
  have hi : H≤2*h := by
    have lt := Nat.lt_pow_of_log_lt (by decide : 1<2) (Nat.lt_succ_self (Nat.log 2 H))
    rw [pow_succ] at lt
    dsimp [h];omega
  have pos : 0<(h:ℝ) := by dsimp [h];positivity
  have nonneg : 0≤binSum p p := sum_nonneg fun _ _ => weight_nonneg ..
  calc
    _ ≤ ((certificate (2*h) (2*h)).factorization p:ℝ) := by exact_mod_cast energy_valuation hp ha endpt hi
    _ = weight p h*(h:ℝ)^5 := by unfold weight;field_simp
    _ ≤ binSum p p*(H:ℝ)^5 := mul_le_mul (member_weight (p:=p) (by omega : H≤p))
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast lo) _) (by positivity) nonneg
    _ = _ := mul_comm ..

def AllWindowMoments (c : ℝ) (p : ℕ) : Prop :=
  ∀ a H : ℕ, 1≤a → a+H<p → (((pairEnergy p a H).choose 2:ℕ):ℝ)*p ≤ (H:ℝ)^5*(log p)^c

theorem all_window_moments {p : ℕ} {c : ℝ} (hp : p.Prime) (good : MomentGood c p) :
    AllWindowMoments c p := by
  intro a H ha endpt
  have h := mul_le_mul_of_nonneg_right (normalized_energy hp ha endpt) (Nat.cast_nonneg p)
  exact h.trans (by rw [mul_assoc];exact mul_le_mul_of_nonneg_left good (by positivity))

theorem all_window_moments_density {c : ℝ} (hc : 2<c) :
    Tendsto (fun X => primeFraction X (AllWindowMoments c)) atTop (𝓝 1) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (moment_good_density hc) tendsto_const_nhds
  · apply Eventually.of_forall
    intro X
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro p hp
    obtain ⟨hin,ok⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hin,all_window_moments (Nat.mem_primesLE.mp hin).2 ok⟩
  · filter_upwards [Nat.tendsto_primeCounting.eventually_gt_atTop 0] with X hx
    rw [primeFraction,div_le_iff₀ (Nat.cast_pos.mpr hx),one_mul]
    exact_mod_cast (card_filter_le ..).trans_eq (Nat.primesLE_card_eq_primeCounting X)

theorem power_window_moments {p a H : ℕ} {b : ℝ} (hp : p.Prime) (good : PowerMoment b p)
    (ha : 1≤a) (endpt : a+H<p) :
    (((pairEnergy p a H).choose 2:ℕ):ℝ)*(p:ℝ)^b ≤ (H:ℝ)^5 := by
  have h := mul_le_mul_of_nonneg_right (normalized_energy hp ha endpt) (rpow_nonneg (Nat.cast_nonneg p) b)
  rw [mul_assoc] at h
  simpa only [mul_one] using h.trans (mul_le_mul_of_nonneg_left good (by positivity : 0≤(H:ℝ)^5))

#print axioms normalized_energy
#print axioms AllWindowMoments
#print axioms all_window_moments
#print axioms all_window_moments_density
#print axioms power_window_moments
end
end Erdos478.PrimeSpacing
