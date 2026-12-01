import Erdos41NonuniformDigitBound
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Density bounds at every integer cutoff, including the cube-root
normalization in the pinned triple-sum problem. -/

open Finset Filter Real Set Erdos41 Erdos41DigitCutStates Erdos41RadixCompletions
  Erdos41NonuniformDigitBound
open scoped Topology

namespace Erdos41RecognizedTripleSums

def Programs (A : Set ℕ) (b : ℕ) (W : ℕ → ℕ) : Prop :=
  ∀ L, ∃ step : ℕ → Fin (W L) → ℕ → Fin (W L), ∃ start accept,
    Recognizes A b L step start accept

theorem finite_count {A : Set ℕ} (sidon : NtupleCondition A 2) {b : ℕ} (hb : 1 < b)
    {W : ℕ → ℕ} (program : Programs A b W) (N : ℕ) :
    (A ∩ Set.Icc 1 N).ncard ≤ 1+(b-1)*(Nat.log b N+1)*W (Nat.log b N+1) := by
  let L := Nat.log b N+1
  obtain ⟨step,start,accept,ok⟩ := program L
  have sub : A ∩ Set.Icc 1 N ⊆ (windowSet A b L : Set ℕ) :=
    fun _ h => mem_window.mpr ⟨h.2.2.trans_lt (Nat.lt_pow_succ_log_self hb N),h.1⟩
  have e := Set.ncard_le_ncard sub (Finset.finite_toSet _)
  simpa only [Set.ncard_coe_finset,Fintype.card_fin] using
    e.trans (by simpa only [Set.ncard_coe_finset,Fintype.card_fin,L] using bound sidon (Nat.zero_lt_of_lt hb) ok)

theorem density {A : Set ℕ} (sidon : NtupleCondition A 2) {b : ℕ} (hb : 1 < b)
    {W : ℕ → ℕ} (program : Programs A b W) {γ : ℝ} (gp : 0 < γ)
    (small : Tendsto (fun L : ℕ => ((L*W L:ℕ):ℝ)/((b:ℝ)^γ)^L) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => ((A ∩ Set.Icc 1 N).ncard:ℝ)/(N:ℝ)^γ) atTop (𝓝 0) := by
  let r := (b:ℝ)^γ
  have hr : 1 < r := Real.one_lt_rpow (by exact_mod_cast hb) gp
  have rp : 0 < r := zero_lt_one.trans hr
  have up : Tendsto (Nat.log b) atTop atTop := tendsto_atTop.mpr fun k =>
    (eventually_ge_atTop (b^k)).mono fun _ e => Nat.le_log_of_pow_le hb e
  have lu : Tendsto (fun N : ℕ => Nat.log b N + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp up
  have dec : Tendsto (fun L : ℕ => 1 / r^L) atTop (𝓝 0) := by
    simpa using tendsto_pow_const_div_const_pow_of_one_lt 0 hr
  have est : Tendsto (fun L : ℕ => r*(1/r^L + ((b-1:ℕ):ℝ)*(((L*W L:ℕ):ℝ)/r^L))) atTop (𝓝 0) := by
    simpa using (dec.add (small.const_mul ((b-1:ℕ):ℝ))).const_mul r
  apply squeeze_zero' (Eventually.of_forall (fun N => div_nonneg (Nat.cast_nonneg _)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _))) _ (est.comp lu)
  filter_upwards [eventually_ge_atTop (1:ℕ)] with N pos
  let j := Nat.log b N
  have pow_bound : (b:ℝ)^j ≤ N := by exact_mod_cast Nat.pow_log_le_self b (by omega : N ≠ 0)
  have denom : r^j ≤ (N:ℝ)^γ := calc
    r^j = ((b:ℝ)^j)^γ := by
      dsimp [r];rw [←Real.rpow_mul_natCast (Nat.cast_nonneg b),mul_comm,Real.rpow_natCast_mul (Nat.cast_nonneg b)]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) pow_bound gp.le
  have e : ((A ∩ Set.Icc 1 N).ncard:ℝ) ≤ 1+((b-1:ℕ):ℝ)*(((j+1)*W (j+1):ℕ):ℝ) := by
    exact_mod_cast (by simpa [j,Nat.mul_assoc] using finite_count sidon hb program N)
  change _ ≤ r*(1/r^(j+1)+((b-1:ℕ):ℝ)*((((j+1)*W (j+1):ℕ):ℝ)/r^(j+1)))
  calc
    _ ≤ (1+((b-1:ℕ):ℝ)*(((j+1)*W (j+1):ℕ):ℝ))/r^j :=
      div_le_div₀ (by positivity) e (pow_pos rp _) denom
    _ = _ := by rw [pow_succ];field_simp [ne_of_gt rp]

theorem triple_liminf {A : Set ℕ} (triples : NtupleCondition A 3) {b : ℕ} (hb : 1 < b)
    {W : ℕ → ℕ} (program : Programs A b W)
    (small : Tendsto (fun L : ℕ => ((L*W L:ℕ):ℝ)/((b:ℝ)^(1/3:ℝ))^L) atTop (𝓝 0)) :
    atTop.liminf (fun N : ℕ => ((A ∩ Set.Icc 1 N).ncard:ℝ)/(N:ℝ)^(1/3:ℝ)) = 0 :=
  (density (pair_of_triple triples) hb program (by norm_num : (0:ℝ)<1/3) small).liminf_eq

theorem fixed_width {A : Set ℕ} (sidon : NtupleCondition A 2) {b : ℕ} (hb : 1 < b)
    {W : ℕ} (program : Programs A b (fun _ => W)) {γ : ℝ} (gp : 0 < γ) :
    Tendsto (fun N : ℕ => ((A ∩ Set.Icc 1 N).ncard:ℝ)/(N:ℝ)^γ) atTop (𝓝 0) := by
  apply density sidon hb program gp
  have hr := Real.one_lt_rpow (by exact_mod_cast hb : (1:ℝ)<b) gp
  simpa [Nat.cast_mul, mul_div_right_comm] using
    (tendsto_pow_const_div_const_pow_of_one_lt 1 hr).mul_const (W:ℝ)

end Erdos41RecognizedTripleSums
