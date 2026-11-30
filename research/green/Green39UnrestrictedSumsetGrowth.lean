import Green39DoubleCatalogueCosts
import Green39SmallSumsetCoverTail
import Green39FewImages

/-! # Every translate cover expands all sets of at least the sample size -/

open Real Filter Topology Finset Green39SmallSumsetCoverTail Green39TypicalPairMaximum
open Green39DoubleSelectionBudgets Green39DoubleCatalogueCosts Green39SparseSumFibres
open Green39TripleEntropy Green39IndependentSliceProbability
open scoped Classical Pointwise

namespace Green39UnrestrictedSumsetGrowth

theorem sparse_rate {β : ℝ} (bp : 0 < β) (quarter : β < 1/4) :
    ∀ᶠ k : ℕ in atTop, ∀ (G : Type*) [Fintype G] [AddCommGroup G],
      (Fintype.card G).sqrt=k →
      chance (fun A : Finset G => sparse A (2*levels k) ∧ smallMixedCover k ⌊β*k*log k⌋₊ A) k ≤ 1/(k:ℝ) := by
  let a := (β+1/4)/2
  have ab : β < a := by dsimp [a];linarith
  have half : 0 < 1/2-2*a := by dsimp [a];linarith
  have ap := bp.trans ab
  have gap := sub_pos.mpr ab
  have top : Tendsto (fun k : ℕ => log (k:ℝ)) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [top.eventually (polynomial_domination (C:=8100) half (by norm_num) 7),
    top.eventually (polynomial_domination (b:=1) (C:=4*a/(a-β)) zero_lt_one (by positivity) 1),
    top.eventually (polynomial_domination (b:=1/2) (C:=40) (by norm_num) (by norm_num) 2),
    top.eventually_ge_atTop (log 4),top.eventually_ge_atTop (1/β),
    top.eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2:ℕ)] with k dom lar probeBig four huge zz kp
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
  have mp : (0:ℝ)< m := by exact_mod_cast Nat.floor_pos.mpr big
  have lar' : (4*a/(a-β))*log k ≤ (k:ℝ) := by simpa only [pow_one,one_mul,exp_log kk] using lar
  obtain ⟨room,ratio⟩ := ratio_room kk zz bp ab (by linarith) nr mr lar'
  have mz : (m:ℝ) ≤ k*log k := mr.trans (by nlinarith only [mul_le_mul_of_nonneg_right (show β≤1 by linarith) (mul_nonneg kk.le (zero_le_one.trans zz))])
  have rm : k+m<N := by exact_mod_cast (show (k:ℝ)+m<N by linarith only [room])
  have lg := Green39FewImages.sqrt_log_cap (p:=N) eq (by omega)
  have cap : log (N:ℝ)≤4*log k := by linarith only [lg,four,zz]
  have pb : 40*(log k)^2 ≤ exp (log k/2) := by simpa only [pow_one,one_div,inv_mul_eq_div] using probeBig
  obtain ⟨mass,fit,first,second⟩ := selection_costs (m:=m) (log k) zz pb (exp_log kk) np cap mz (level_cost zz)
  have tail := Green39SmallSumsetCoverTail.finite_bound (G:=G) (by omega : 0<k) nsq rm mass fit first second
  have bud := (bounds zz pb).2.2.2.2.2
  have ent := Green39DoubleCatalogueCosts.catalogue_exp (h:=h) nz zz cap bud
  have pen := penalty kk mp (zero_lt_one.trans_le zz) nr mz room ratio (exp_log kk)
  have eg := Green39DoubleCatalogueCosts.entropy_gap zz dom
  apply tail.trans
  calc
    _ ≤ exp (4000*exp (log k/2)*(log k)^5) * exp (-(Green39FixedTemplateTails.floor N k m)^2/(2*(k:ℝ)*(m:ℝ)^2)) :=
      mul_le_mul_of_nonneg_right ent (exp_nonneg _)
    _ ≤ exp (-log k) := by
      rw [←exp_add]
      apply exp_le_exp.mpr
      unfold Green39FixedTemplateTails.floor
      rw [neg_div]
      linarith only [pen,eg]
    _ = _ := by rw [exp_neg,exp_log kk,one_div]

theorem lower_rate {β : ℝ} (bp : 0<β) (bq : β<1/4) :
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

end Green39UnrestrictedSumsetGrowth
