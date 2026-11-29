import ThetaOddTotientMass
import ThetaSignedRowRemainder

/-! Quantitative cost of separating the signs of the rowwise overshoot. -/
noncomputable section
open Finset Real Filter Topology
namespace Arxiv.«2501.03234».ThetaRowVariationLower
open ThetaRowLabelPacking ThetaOddTotientMass ThetaSignedRowRemainder

theorem key_mass {L s : ℕ} (hs : s ≤ 1) (hL : 8 ≤ (harmonic L : ℝ)) :
    (harmonic L : ℝ)^2/192 ≤ ∑ z ∈ keys (2*L+1) s, weight z.1 z.2.2 := by
  let K := 2*L+1
  have hhar : ∑ n ∈ range K, 1/(2*(n : ℝ)+3) ≥ (harmonic L : ℝ)/3 := by
    calc
      _ = ∑ n ∈ range L, 1/(3*((n : ℝ)+1)) := by simp [harmonic,div_eq_mul_inv,mul_inv_rev,← sum_mul]
      _ ≤ ∑ n ∈ range L, 1/(2*(n : ℝ)+3) := by
        apply sum_le_sum
        intro n _
        apply div_le_div_of_nonneg_left zero_le_one (by positivity)
        linarith only [Nat.cast_nonneg (α := ℝ) n]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by dsimp [K]; omega)) (fun _ _ _ => by positivity)
  have hsum : (∑ z ∈ keys K s, weight z.1 z.2.2) =
      (∑ b ∈ denoms K, phiWeight b)*(∑ n ∈ range K, 1/(2*(n : ℝ)+3))/8 := by
    unfold keys
    rw [sum_sigma, sum_mul, sum_div]
    apply sum_congr rfl
    intro b hb
    obtain ⟨hbK,hb₂⟩ := mem_filter.mp hb
    have h₃ := (mem_Icc.mp hbK).1
    have hcard : 2*((residues b s).card : ℝ)=b.totient := by exact_mod_cast class_card h₃ hb₂ hs
    rw [sum_product]
    simp only [sum_const,nsmul_eq_mul]
    rw [mul_sum,mul_sum,sum_div]
    apply sum_congr rfl
    intro n _
    unfold weight phiWeight
    rw [← hcard]
    have hbp : (0 : ℝ)<b := Nat.cast_pos.mpr (by omega)
    field_simp
    <;> ring
  have ht := weight_lower L
  change _ ≤ ∑ b ∈ denoms K, phiWeight b at ht
  have hhalf : (harmonic L : ℝ)/8 ≤ (harmonic L : ℝ)/4-1 := by linarith
  have hprod := mul_le_mul (hhalf.trans ht) hhar (by positivity : 0 ≤ (harmonic L : ℝ)/3)
    (sum_nonneg fun b _ => by unfold phiWeight; positivity)
  rw [hsum]
  nlinarith only [hprod]

theorem finite {p L s t : ℕ} [Fact p.Prime] (hp : p%2=1) (hs : s ≤ 1)
    (hL : 8 ≤ (harmonic L : ℝ)) (hK : 16*(cap (2*L+1))^2 ≤ p) (ht : t*t ≤ p)
    (F : ℕ → ℝ) (hF : ∀ h ∈ evenRows p, |F h| ≤ t) :
    (p : ℝ)*(harmonic L : ℝ)^2/192 ≤ variation p s F := by
  have h := mul_le_mul_of_nonneg_left (key_mass hs hL) (Nat.cast_nonneg (α := ℝ) p)
  exact (show (p : ℝ)*(harmonic L : ℝ)^2/192 ≤ _ by simpa only [mul_div_assoc] using h).trans
    (finite_lower hp hK ht F hF)

def root (p : ℕ) : ℕ := ⌊(p : ℝ)^(1/8 : ℝ)⌋₊

theorem root_cap {p : ℕ} (h : 324 ≤ root p) : 16*(cap (2*root p+1))^2 ≤ p := by
  let L := root p
  have hpos : 0<L := by change 324 ≤ L at h; omega
  have hk : 2*L+1 ≤ 3*L := by omega
  have hkc : cap (2*L+1) ≤ 81*L^3 := by
    unfold cap
    calc
      _ ≤ (9*L)*(3*L)^2 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hk 2)
      _ = _ := by ring
  have hm : 16*(cap (2*L+1))^2 ≤ 16*(81*L^3)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hkc 2)
  have hsq : 16*81^2 ≤ L^2 := by exact (Nat.pow_le_pow_left h 2 : 324^2 ≤ L^2)
  have hp₈ : L^8 ≤ p := by
    have hf : (L : ℝ) ≤ (p : ℝ)^(1/8 : ℝ) := Nat.floor_le (rpow_nonneg (Nat.cast_nonneg _) _)
    have hh := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) L) hf 8
    rw [← Real.rpow_natCast ((p : ℝ)^(1/8 : ℝ)) 8,← Real.rpow_mul (Nat.cast_nonneg _)] at hh
    norm_num at hh
    exact_mod_cast hh
  apply hm.trans (le_trans _ hp₈)
  calc
    _ = (16*81^2)*L^6 := by ring
    _ ≤ L^2*L^6 := Nat.mul_le_mul_right _ hsq
    _ = _ := by ring

theorem log_root {p : ℕ} (hp : 0<p) : log p/8 ≤ (harmonic (root p) : ℝ) := by
  have h := Nat.lt_floor_add_one ((p : ℝ)^(1/8 : ℝ))
  have hpos := (Nat.cast_pos.mpr hp : (0 : ℝ)<p)
  have hv := Real.log_le_log (rpow_pos_of_pos hpos _) h.le
  rw [Real.log_rpow hpos] at hv
  have hh := log_add_one_le_harmonic (root p)
  push_cast at hh
  change _ ≤ log ((root p : ℝ)+1) at hv
  linarith only [hh,hv]

theorem original_rows : ∀ᶠ p : ℕ in atTop, p.Prime → Odd p →
    ∀ s ≤ 1, ∀ t : ℕ, t*t ≤ p → ∀ F : ℕ → ℝ, (∀ h ∈ evenRows p, |F h| ≤ t) →
      (p : ℝ)*(log p)^2/12288 ≤ variation p s F := by
  have hx : Tendsto (fun p : ℕ => (p : ℝ)^(1/8 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hr : Tendsto root atTop atTop := tendsto_nat_floor_atTop.comp hx
  have hl : Tendsto (fun p : ℕ => log p) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hr.eventually_ge_atTop 324,hl.eventually_ge_atTop 64] with p hrp hlp hprime ho s hs t ht F hF
  let : Fact p.Prime := ⟨hprime⟩
  have hlog := log_root hprime.pos
  have h₁ : 8 ≤ (harmonic (root p) : ℝ) := by linarith
  have h₂ := finite (Nat.odd_iff.mp ho) hs h₁ (root_cap hrp) ht F hF
  have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ log p/8) hlog 2
  have hh := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg (α := ℝ) p)
  nlinarith only [hh,h₂]

#print axioms key_mass
#print axioms finite
#print axioms original_rows
end Arxiv.«2501.03234».ThetaRowVariationLower
