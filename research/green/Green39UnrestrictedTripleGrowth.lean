import Green39TripleEntropy
import Green39TripleBudgets

/-! # Every translate cover of a uniform critical sample has a large triple set -/

open Real Filter Topology Finset Green39UnrestrictedCoverBound Green39TripleBudgets
open Green39TripleEntropy Green39IndependentSliceProbability
open scoped Classical Pointwise

namespace Green39UnrestrictedTripleGrowth

theorem lower_rate {β : ℝ} (bp : 0 < β) (quarter : β < 1/4) :
    ∀ᶠ k : ℕ in atTop, ∀ (G : Type*) [Fintype G] [AddCommGroup G],
      (Fintype.card G).sqrt=k →
      chance (smallTripleCover (G:=G) ⌊β*k*log k⌋₊) k ≤ 1/(k:ℝ) := by
  let a := (β+1/4)/2
  have ab : β < a := by dsimp [a];linarith
  have half : 0 < 1/2-2*a := by dsimp [a];linarith
  have ap := bp.trans ab
  have gap := sub_pos.mpr ab
  have top : Tendsto (fun k : ℕ => log (k:ℝ)) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [top.eventually (polynomial_domination (C:=70) half (by norm_num) 4),
    top.eventually (polynomial_domination (b:=1) (C:=4*a/(a-β)) zero_lt_one (by positivity) 1),
    top.eventually_ge_atTop (log 4),top.eventually_ge_atTop (1/β),
    top.eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2:ℕ)] with k dom lar four huge zz kp
  intro G _ _ eq
  let N := Fintype.card G
  let m := ⌊β*k*log k⌋₊
  let s := sampleBudget k
  let h := shiftBudget k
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
  obtain ⟨sp,sk,cost,bud⟩ := budget_bounds (k:=k) (by omega) zz
  have cost' : m ≤ h*s := by exact_mod_cast mz.trans cost
  have rm : k+m<N := by exact_mod_cast (show (k:ℝ)+m<N by linarith only [room])
  have tail := finite_bound (G:=G) sp sk nsq cost' rm
  have lg := Green39FewImages.sqrt_log_cap (p:=N) eq (by omega)
  have ent := catalogue_exp (h:=h) (s:=s) nz (show 1≤k by omega) (by linarith only [lg,four,zz] : log (N:ℝ)≤4*log k) bud
  have pen := penalty kk mp (zero_lt_one.trans_le zz) nr mz room ratio (exp_log kk)
  have eg := entropy_gap zz dom
  apply tail.trans
  calc
    _ ≤ exp (32*exp (log k/2)*(log k)^2) * exp (-(Green39FixedTemplateTails.floor N k m)^2/(2*(k:ℝ)*(m:ℝ)^2)) :=
      mul_le_mul_of_nonneg_right ent (exp_nonneg _)
    _ ≤ exp (-log k) := by
      rw [←exp_add]
      apply exp_le_exp.mpr
      unfold Green39FixedTemplateTails.floor
      rw [neg_div]
      linarith only [pen,eg]
    _ = _ := by rw [exp_neg,exp_log kk,one_div]

#print axioms lower_rate

end Green39UnrestrictedTripleGrowth
