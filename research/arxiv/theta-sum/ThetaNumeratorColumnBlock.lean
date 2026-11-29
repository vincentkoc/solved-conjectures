import ThetaNumeratorColumnDiscrepancy

/-! Partial summation inside an arbitrary clipped dyadic denominator interval. -/
namespace Arxiv.«2501.03234».ThetaNumeratorColumnBlock
open Finset Real ThetaCotangentTriangle ThetaReciprocalCutoff ThetaShortReciprocalBlocks
open ThetaReciprocalPrefixes
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def chunk (p : ℕ) [Fact p.Prime] (k lo i : ℕ) :=
  (∑ j∈Ico (max lo (2^i)) (min (p/2) (2^(i+1))),weight p (2*j+1)*sgn p j k)/(p:ℝ)

private theorem clip {i k lo : ℕ} {D : ℝ} (hD : 0≤D)
    (h : ∀ a,2^i≤a → ∀ n,a+n≤2^(i+1) → a+n≤p/2 → |∑ r∈range n,sgn p (a+r) k|≤(2:ℝ)^i*D) :
    |chunk p k lo i|≤D := by
  let l := max lo (2^i)
  let N := min (p/2) (2^(i+1))
  have hp' : 0<(p:ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hN : N≤p/2 := min_le_left ..
  have hN₂ : N≤2^(i+1) := min_le_right ..
  have hl : 2^i≤l := le_max_right ..
  change |(∑ j∈Ico l N,weight p (2*j+1)*sgn p j k)/(p:ℝ)|≤D
  by_cases hn : l<N
  · let W := fun r : ℕ => weight p (2*(l+r)+1)
    have hpre (n : ℕ) (hm : n≤N-l) := h l hl n (by omega) (by omega)
    have ww := weighted_abs W (fun r => sgn p (l+r) k) (n:=N-l) (mul_nonneg (by positivity) hD)
      (by dsimp [W];apply (weight_pos (by omega) (by omega)).le)
      (by intro r hr;dsimp [W];apply (weight_pos (by omega) (by omega)).le)
      (by intro r hr;dsimp [W];apply weight_antitone <;> omega) hpre
    have hw : W 0≤(p:ℝ)/(2:ℝ)^i := by
      dsimp [W]
      apply (weight_le (by omega) (by omega)).trans
      apply div_le_div_of_nonneg_left hp'.le (by positivity)
      exact_mod_cast (show 2^i≤2*(l+0)+1 by omega)
    rw [abs_div,abs_of_pos hp',div_le_iff₀ hp',sum_Ico_eq_sum_range]
    apply (ww.trans (mul_le_mul_of_nonneg_left hw (mul_nonneg (by positivity) hD))).trans_eq
    field_simp
  · rw [Ico_eq_empty_of_le (by omega),sum_empty,zero_div,abs_zero];exact hD

theorem trivial (k lo i : ℕ) : |chunk p k lo i|≤2 := by
  apply clip (by norm_num)
  intro a ha n hn hm
  have hab : |∑ r∈range n,sgn p (a+r) k|≤n := by
    apply (abs_sum_le_sum_abs ..).trans
    calc _ ≤ ∑ _r∈range n,(1:ℝ) := sum_le_sum (fun r _ => by unfold sgn quotientSign;split_ifs <;> norm_num)
         _ = _ := by simp
  have ht : n≤2^i*2 := by rw [pow_succ] at hn;omega
  exact hab.trans (by exact_mod_cast ht)

theorem analytic {K : ℝ} (hK : 1≤K) (hb : PrefixBound p K) (hp : p%2=1)
    {t k : ℕ} (ht : 2≤t) (ht₂ : t≤p/2) (hk : k<p/2) (lo i : ℕ) :
    |chunk p k lo i|≤4/t+512*((harmonic t:ℝ)+2)*K/(((i:ℝ)+1)*sqrt ((i:ℝ)+1)) := by
  have hh : 0≤(harmonic t:ℝ) := by unfold harmonic;positivity
  apply clip (by positivity)
  intro a ha n htop hm
  exact ThetaNumeratorColumnDiscrepancy.finite hK hb hp ht ht₂ hk ha htop hm

#print axioms trivial
#print axioms analytic
end
end Arxiv.«2501.03234».ThetaNumeratorColumnBlock
