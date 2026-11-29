import HosoyaShiftedGcdPrimePowers

/-! Tightness for the entire shifted gcd, uniformly over moving intercepts. -/
namespace Arxiv.«2211.10788».ShiftedGcdLaw
open Finset Filter Real Topology CunninghamChain.PrimeSeedSieve ElliottHalberstamConjecture ShiftedPrimeTails
noncomputable section

theorem clipping_tightness (bv : BombieriVinogradov) (c d : ℕ) (dp : 0<d) {ε : ℝ} (ep : 0<ε) :
    ∃ J : ℕ, ∀ᶠ x : ℕ in atTop, ∀ j≥J, ∀ r≤x.sqrt,
      ((mismatches x j c r d).card:ℝ)/x.primeCounting<ε := by
  have third : 0<ε/3 := by positivity
  obtain ⟨K,large⟩ := (uniform_tail_of_bv bv c d dp third).exists
  let B := K^2
  have decay : Tendsto (fun n : ℕ => (B.primesLE.card:ℝ)/(2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  obtain ⟨n,small⟩ := (decay.eventually_lt_const third).exists
  refine ⟨B^(n+1),?_⟩
  filter_upwards [large,(power_error_limit bv B (n+1)).eventually_lt_const third,eventually_ge_atTop 2]
    with x tail err hx
  intro j jh r rh
  have xp : 0<x.primeCounting := Nat.pos_of_ne_zero fun h => by
    have := Nat.primeCounting_eq_zero_iff.mp h;omega
  have count := mismatch_count x B (n+1) j c r d jh
  have bound : ((mismatches x j c r d).card:ℝ) ≤
      (tailCount x c r d B:ℝ)+∑ q∈B.primesLE,((powerSeeds x c (q^(n+1))).card:ℝ) := by exact_mod_cast count
  have divided := div_le_div_of_nonneg_right bound (Nat.cast_nonneg x.primeCounting)
  rw [add_div] at divided
  have tail' : (tailCount x c r d B:ℝ)/x.primeCounting<ε/3 := tail r rh
  linarith only [divided,power_sum x B n c xp,tail',err,small]

theorem empirical_clipping (bv : BombieriVinogradov) (c d : ℕ) (dp : 0<d) {ε : ℝ} (ep : 0<ε) :
    ∃ J : ℕ, ∀ᶠ x : ℕ in atTop, ∀ j≥J, ∀ r≤x.sqrt,
      ‖empirical x (clipped j.factorial c r d)-empirical x (value c r d)‖<ε := by
  obtain ⟨J,ok⟩ := clipping_tightness bv c d dp (half_pos ep)
  refine ⟨J,?_⟩
  filter_upwards [ok] with x h
  intro j jh r rh
  have b := histogram_coupling x.primesLE (clipped j.factorial c r d) (value c r d)
  rw [Nat.primesLE_card_eq_primeCounting] at b
  change ‖empirical x (clipped j.factorial c r d)-empirical x (value c r d)‖ ≤
    2*((mismatches x j c r d).card:ℝ)/x.primeCounting at b
  rw [mul_div_assoc] at b
  linarith [h j jh r rh]

#print axioms clipping_tightness
#print axioms empirical_clipping
end
end Arxiv.«2211.10788».ShiftedGcdLaw
