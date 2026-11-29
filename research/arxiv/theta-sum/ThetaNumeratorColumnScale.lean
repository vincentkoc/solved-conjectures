import ThetaNumeratorColumnAggregate

/-! Balancing the trivial and completed dyadic blocks at the two-thirds power. -/
namespace Arxiv.«2501.03234».ThetaNumeratorColumnScale
open Finset Real ThetaReciprocalPrefixes ThetaNumeratorColumnAggregate
noncomputable section

theorem balance {X : ℝ} (hX : 1≤X) :
    ∃ T : ℕ,0<T ∧ 2*T+4+1024*X/sqrt (T:ℝ)≤1032*X^(2/3:ℝ) := by
  have hX' : 0<X := by linarith
  let z := X^(2/3:ℝ)
  let T := ⌈z⌉₊
  have hz : 1≤z := one_le_rpow hX (by norm_num)
  have hz' : 0<z := by linarith
  have hl : z≤(T:ℝ) := Nat.le_ceil z
  have hh : (T:ℝ)<z+1 := Nat.ceil_lt_add_one hz'.le
  have hT : 0<T := Nat.ceil_pos.mpr hz'
  have hs : X^(1/3:ℝ)≤ sqrt (T:ℝ) := by
    apply (le_of_eq _).trans (sqrt_le_sqrt hl)
    dsimp [z];rw [sqrt_eq_rpow,←rpow_mul hX'.le];norm_num
  have hdiv : X/sqrt (T:ℝ)≤z := by
    apply (div_le_div_of_nonneg_left hX'.le (rpow_pos_of_pos hX' _) hs).trans_eq
    calc X/(X^(1/3:ℝ)) = X^(1:ℝ)/(X^(1/3:ℝ)) := by rw [rpow_one]
         _ = z := by rw [←rpow_sub hX'];norm_num [z]
  refine ⟨T,hT,?_⟩
  change 2*(T:ℝ)+4+1024*X/sqrt (T:ℝ)≤1032*z
  rw [mul_div_assoc]
  linarith only [hh,hz,hdiv]

theorem finite {p : ℕ} [Fact p.Prime] {K : ℝ} (hK : 1≤K) (hb : PrefixBound p K) (hp : p%2=1)
    {t k lo : ℕ} (ht : 2≤t) (ht₂ : t≤p/2) (htp : p/2≤2^t) (hk : k<p/2) (hlo : 0<lo) :
    |column p k lo|≤1032*(((harmonic t:ℝ)+2)*K)^(2/3:ℝ) := by
  have hh : 0≤(harmonic t:ℝ) := by unfold harmonic;positivity
  have hX : (1:ℝ)≤((harmonic t:ℝ)+2)*K := by
    nlinarith only [hh,hK,mul_nonneg hh (by linarith : 0≤K)]
  obtain ⟨T,hT,hbnd⟩ := balance hX
  apply (ThetaNumeratorColumnAggregate.finite hK hb hp ht ht₂ htp hT hk hlo).trans
  rw [mul_assoc 1024]
  exact hbnd

#print axioms balance
#print axioms finite
end
end Arxiv.«2501.03234».ThetaNumeratorColumnScale
