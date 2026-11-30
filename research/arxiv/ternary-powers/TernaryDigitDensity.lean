import TernaryDigitExceptions
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A uniform power saving for deficient digit multiplicity on translated exponent intervals. -/
namespace Arxiv.«2107.12475».DigitFrequency
open Filter Finset
open scoped Topology

theorem tilt_exists {c : ℝ} (hc : c < 1/3) :
    ∃ z : ℝ, 0 < z ∧ z < 1 ∧ 2+z < 3*z^c := by
  have hd : HasDerivAt (fun x : ℝ => x^c) c 1 := by
    simpa using (Real.hasDerivAt_rpow_const (x:=1) (p:=c) (Or.inl one_ne_zero))
  have hs := hd.hasDerivWithinAt (s:=Set.Iio 1) |>.limsup_slope_le' (lt_irrefl _) hc
  have hp : ∀ᶠ x in 𝓝[<] (1:ℝ), 0 < x := (eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  obtain ⟨z, ⟨hs, hp⟩, hz⟩ := ((hs.and hp).and (self_mem_nhdsWithin : Set.Iio (1:ℝ) ∈ 𝓝[<] 1)).exists
  change z < 1 at hz
  rw [slope_def_field,Real.one_rpow,div_lt_iff_of_neg (sub_neg.mpr hz)] at hs
  exact ⟨z,hp,hz,by linarith⟩

theorem tilted_count (A m h : ℕ) {c z : ℝ} (hz : 0 < z) (hz' : z ≤ 1)
    (hh : (h:ℝ) ≤ c*m) :
    ((exceptions A (3^m*2) h).card : ℝ) ≤
      (1+z) * (3:ℝ)^m * ((2+z)/(3*z^c))^m := by
  have hpow := Real.rpow_le_rpow_of_exponent_ge hz hz' hh
  rw [Real.rpow_mul hz.le,Real.rpow_natCast,Real.rpow_natCast] at hpow
  have b := (mul_le_mul_of_nonneg_left hpow (by positivity :
    0 ≤ ((exceptions A (3^m*2) h).card:ℝ))).trans (lower_tail A m h hz.le hz')
  have p : 0 < z^c := Real.rpow_pos_of_pos hz _
  apply (le_div_iff₀ (pow_pos p m)).2 at b
  calc
    _ ≤ _ := b
    _ = _ := by rw [div_pow,mul_pow]; field_simp

noncomputable def deficient (A N : ℕ) (c : ℝ) : Finset (Fin N) :=
  univ.filter (fun i => ((Nat.digits 3 (2^(A+(i:ℕ)))).count 2 : ℝ) ≤ c * Real.logb 3 N)

theorem uniform_power_saving {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1/3) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ A N : ℕ, 0 < N →
      ((deficient A N c).card : ℝ) / N ≤ 6 * (N:ℝ)^(-δ) := by
  obtain ⟨z,hz,hz',hgap⟩ := tilt_exists hc'
  let ρ := (2+z)/(3*z^c)
  have hr : 0 < ρ := div_pos (by linarith) (mul_pos (by norm_num) (Real.rpow_pos_of_pos hz _))
  have hr' : ρ < 1 := (div_lt_one (by positivity : 0 < 3*z^c)).2 hgap
  refine ⟨-(Real.logb 3 ρ), neg_pos.mpr ?_, ?_⟩
  · simpa using Real.logb_lt_logb (b:=3) (by norm_num) hr hr'
  intro A N hN
  let m := Nat.log 3 N + 1
  let h := ⌊c * Real.logb 3 N⌋₊
  have hNR : 0 < (N:ℝ) := by exact_mod_cast hN
  have hu : N < 3^m := Nat.lt_pow_succ_log_self (by decide) _
  have he : N ≤ 3^m*2 := by omega
  have hm : Real.logb 3 N < (m:ℝ) := by
    apply (Real.logb_lt_iff_lt_rpow (by norm_num : (1:ℝ)<3) hNR).2
    rw [Real.rpow_natCast]
    exact_mod_cast hu
  have hnn : 0 ≤ c * Real.logb 3 N :=
    mul_nonneg hc (Real.logb_nonneg (by norm_num) (by exact_mod_cast hN))
  have hinj : (deficient A N c).card ≤ (exceptions A (3^m*2) h).card := by
    apply card_le_card_of_injOn (Fin.castLE he) _ (Fin.castLE_injective he).injOn
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _, (Nat.le_floor_iff hnn).2 (mem_filter.mp hi).2⟩
  have hb := (show ((deficient A N c).card:ℝ) ≤ (exceptions A (3^m*2) h).card by exact_mod_cast hinj).trans
    (tilted_count A m h hz hz'.le ((Nat.floor_le hnn).trans (mul_le_mul_of_nonneg_left hm.le hc)))
  change _ ≤ (1+z)*(3:ℝ)^m*ρ^m at hb
  have hlo : (3:ℝ)^m ≤ 3*N := by
    have lo := Nat.pow_log_le_self 3 hN.ne'
    dsimp [m]
    rw [pow_succ]
    have : (3:ℝ)^(Nat.log 3 N) ≤ N := by exact_mod_cast lo
    linarith
  have hscale : ρ^m ≤ (N:ℝ)^(Real.logb 3 ρ) := by
    rw [←Real.rpow_natCast]
    calc
      _ ≤ ρ^(Real.logb 3 N) := Real.rpow_le_rpow_of_exponent_ge hr hr'.le hm.le
      _ = _ := by rw [Real.rpow_def_of_pos hr,Real.rpow_def_of_pos hNR,Real.logb,Real.logb]; congr 1; ring
  rw [neg_neg, div_le_iff₀ hNR]
  calc
    _ ≤ _ := hb
    _ ≤ (2*(3*(N:ℝ))) * (N:ℝ)^(Real.logb 3 ρ) := by
      gcongr
      linarith
    _ = _ := by ring

theorem uniform_density_one {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1/3) (start : ℕ → ℕ) :
    Tendsto (fun N : ℕ => ((deficient (start N) N c).card : ℝ)/N) atTop (𝓝 0) := by
  obtain ⟨δ,hδ,h⟩ := uniform_power_saving hc hc'
  apply squeeze_zero' (Eventually.of_forall (fun n => by positivity))
    ((eventually_gt_atTop (0:ℕ)).mono (fun n hn => h (start n) n hn))
  simpa using (tendsto_rpow_neg_atTop hδ |>.comp tendsto_natCast_atTop_atTop).const_mul 6

/-- The exceptional proportion for the pointwise logarithmic threshold, with the
same exponent domain and base-three digit list as the canonical conjecture. -/
theorem original_density_one {c : ℝ} (hc : 0 ≤ c) (hc' : c < 1/3) :
    Tendsto (fun N : ℕ => ((univ.filter (fun i : Fin N => 8 < (i:ℕ) ∧
      ((Nat.digits 3 (2^(i:ℕ))).count 2 : ℝ) ≤ c * Real.logb 3 (i:ℕ))).card : ℝ)/N)
      atTop (𝓝 0) := by
  classical
  apply squeeze_zero' (Eventually.of_forall (fun n => by positivity)) _
    (uniform_density_one hc hc' (fun _ => 0))
  apply Eventually.of_forall
  intro N
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg N)
  exact_mod_cast (show (univ.filter (fun i : Fin N => 8 < (i:ℕ) ∧
    ((Nat.digits 3 (2^(i:ℕ))).count 2 : ℝ) ≤ c * Real.logb 3 (i:ℕ))).card ≤
    (deficient 0 N c).card from card_le_card (by
      intro i hi
      obtain ⟨hi8,hle⟩ := (mem_filter.mp hi).2
      have hip : 0 < ((i:ℕ):ℝ) := by exact_mod_cast (show 0 < (i:ℕ) by omega)
      have hiN : ((i:ℕ):ℝ) < N := by exact_mod_cast i.isLt
      apply mem_filter.mpr
      refine ⟨mem_univ _, ?_⟩
      simpa using hle.trans (mul_le_mul_of_nonneg_left
        (Real.logb_lt_logb (by norm_num : (1:ℝ)<3) hip hiN).le hc)))

#print axioms Arxiv.«2107.12475».DigitFrequency.original_density_one
#print axioms Arxiv.«2107.12475».DigitFrequency.tilt_exists
#print axioms Arxiv.«2107.12475».DigitFrequency.tilted_count
#print axioms Arxiv.«2107.12475».DigitFrequency.uniform_power_saving
#print axioms Arxiv.«2107.12475».DigitFrequency.uniform_density_one
end Arxiv.«2107.12475».DigitFrequency
