import Green39CompressedCoverProbability
import Green39PrescribedCoverRates
import Green39SmallSumsetCoverTail
import Green39FewImages

/-! # The half-logarithmic barrier for mixed sumsets of unrestricted covers -/

open Real Filter Topology Finset Green39SmallSumsetCoverTail Green39TypicalPairMaximum
open Green39DoubleSelectionBudgets Green39DoubleCatalogueCosts Green39SparseSumFibres
open Green39TripleEntropy Green39IndependentSliceProbability
open scoped Classical Pointwise

namespace Green39HalfExpansion

theorem sparse_rate {β : ℝ} (bp : 0 < β) (halfBound : β < 1/2) :
    ∀ᶠ k : ℕ in atTop, ∀ (G : Type*) [Fintype G] [AddCommGroup G],
      (Fintype.card G).sqrt=k →
      chance (fun A : Finset G => sparse A (2*levels k) ∧ smallMixedCover k ⌊β*k*log k⌋₊ A) k ≤ 1/(k:ℝ) := by
  let a := (β+1/2)/2
  have ab : β < a := by dsimp [a];linarith
  have half : 0 < 1/2-a := by dsimp [a];linarith
  have ap := bp.trans ab
  have ao : a<1 := by dsimp [a];linarith
  have top : Tendsto (fun k : ℕ => log (k:ℝ)) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [top.eventually (polynomial_domination (C:=8100) half (by norm_num) 7),
    Green39PrescribedCoverRates.uniform_tail bp ab ao,
    top.eventually (polynomial_domination (b:=1/2) (C:=40) (by norm_num) (by norm_num) 2),
    top.eventually_ge_atTop (log 4),top.eventually_ge_atTop (1/β),
    top.eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2:ℕ)] with k dom fixedRate probeBig four huge zz kp
  intro G _ _ eq
  let N := Fintype.card G
  let m := ⌊β*k*log k⌋₊
  let h := short (log k)
  have kk : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have ko : (1:ℝ)≤k := by exact_mod_cast (show 1≤k by omega)
  have np : 0 < N := Fintype.card_pos
  let : NeZero N := ⟨np.ne'⟩
  have nsq : k*k ≤ N := by rw [←eq];simpa [sq,N] using Nat.sqrt_le' N
  have nr : (k:ℝ)^2 ≤ N := by rw [sq];exact_mod_cast nsq
  have nz : 2≤N := by nlinarith only [nsq,kp]
  have big : 1 ≤ β*(k:ℝ)*log k := by
    have v := (div_le_iff₀ bp).mp huge
    nlinarith only [mul_le_mul_of_nonneg_right ko (mul_nonneg bp.le (zero_le_one.trans zz)),v]
  have mr : (m:ℝ) ≤ β*k*log k := Nat.floor_le (zero_le_one.trans big)
  have mz : (m:ℝ) ≤ k*log k := mr.trans (by nlinarith only [mul_le_mul_of_nonneg_right (show β≤1 by linarith) (mul_nonneg kk.le (zero_le_one.trans zz))])
  have lg := Green39FewImages.sqrt_log_cap (p:=N) eq (by omega)
  have cap : log (N:ℝ)≤4*log k := by linarith only [lg,four,zz]
  have pb : 40*(log k)^2 ≤ exp (log k/2) := by simpa only [pow_one,one_div,inv_mul_eq_div] using probeBig
  obtain ⟨mass,fit,first,second⟩ := selection_costs (m:=m) (log k) zz pb (exp_log kk) np cap mz (level_cost zz)
  let E := exp (5*log k-exp ((1-a)*log k)/log k)
  have en : 0≤E := exp_nonneg _
  have tail := Green39CompressedCoverProbability.catalogue_bound (G:=G) (by omega : 0<k) nsq en (fixedRate G eq) mass fit first second
  have bud := (bounds zz pb).2.2.2.2.2
  have ent := Green39DoubleCatalogueCosts.catalogue_exp (h:=h) nz zz cap bud
  have eg := Green39NewmanExponent.entropy_gap zz dom
  apply tail.trans
  calc
    _ ≤ exp (4000*exp (log k/2)*(log k)^5)*E := mul_le_mul_of_nonneg_right ent en
    _ ≤ exp (-log k) := by
      dsimp only [E]
      rw [←exp_add]
      apply exp_le_exp.mpr
      linarith only [eg]
    _ = _ := by rw [exp_neg,exp_log kk,one_div]

theorem lower_rate {β : ℝ} (bp : 0<β) (bq : β<1/2) :
    ∀ᶠ k : ℕ in atTop, ∀ (G : Type*) [Fintype G] [AddCommGroup G], (Fintype.card G).sqrt=k →
      chance (smallMixedCover (G:=G) k ⌊β*k*log k⌋₊) k ≤ 2/(k:ℝ) := by
  filter_upwards [sparse_rate bp bq,typical] with k regular atypical
  intro G _ _ eq
  let m := ⌊β*k*log k⌋₊
  let P := fun A : Finset G => sparse A (2*levels k)
  have sub := Green39TypicalDifferenceSet.chance_mono k (P:=smallMixedCover (G:=G) k m) (Q:=fun A => (P A ∧ smallMixedCover k m A) ∨ ¬P A) (by
    intro A good
    by_cases sp : P A
    · exact Or.inl ⟨sp,good⟩
    · exact Or.inr sp)
  have h := sub.trans ((Green39SharpAffineHoles.chance_or k ..).trans (add_le_add (regular G eq) (atypical G eq)))
  exact h.trans (by rw [←add_div];norm_num)

#print axioms sparse_rate
#print axioms lower_rate

end Green39HalfExpansion
