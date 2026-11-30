import Green39NewmanExponent
import Green39FewImages

/-! # Probability of success for a fixed centre set below coefficient one -/

open Real Filter Topology Finset Green39TripleEntropy Green39IndependentSliceProbability
open scoped Classical Pointwise

namespace Green39PrescribedCoverRates

theorem uniform_tail {β a : ℝ} (bp : 0<β) (ab : β<a) (upper : a<1) :
    ∀ᶠ k : ℕ in atTop, ∀ (G : Type*) [Fintype G] [AddCommGroup G], (Fintype.card G).sqrt=k →
      ∀ T : Finset G, T.card ≤ ⌊β*k*log k⌋₊ →
        chance (fun A => A+T=univ) k ≤ exp (5*log k-exp ((1-a)*log k)/log k) := by
  have ap := bp.trans ab
  have gap := sub_pos.mpr ab
  have top : Tendsto (fun k : ℕ => log (k:ℝ)) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [top.eventually (polynomial_domination (b:=1) (C:=4*a/(a-β)) zero_lt_one (by positivity) 1),
    top.eventually_ge_atTop (log 4),top.eventually_ge_atTop (1/β),top.eventually_ge_atTop (1:ℝ),eventually_ge_atTop (2:ℕ)] with k lar four huge zz kp
  intro G _ _ eq T small
  let N := Fintype.card G
  let m := ⌊β*k*log k⌋₊
  have kk : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have ko : (1:ℝ)≤k := by exact_mod_cast (show 1≤k by omega)
  have np : 0 < N := Fintype.card_pos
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
  have nn : (0:ℝ)<N := by exact_mod_cast np
  have nle : (N:ℝ)≤exp (4*log k) := (log_le_iff_le_exp nn).mp cap
  have extra : (N:ℝ)+1≤exp (5*log k) := by
    calc
      (N:ℝ)+1 ≤ 2*N := by exact_mod_cast (show N+1 ≤ 2*N by omega)
      _ ≤ (k:ℝ)*exp (4*log k) := mul_le_mul (by exact_mod_cast kp) nle nn.le kk.le
      _ = _ := by
        calc
          _ = exp (log k)*exp (4*log k) := by rw [exp_log kk]
          _ = _ := by rw [←exp_add];congr 1;ring
  have pen := Green39NewmanExponent.linear_penalty kk mp (zero_lt_one.trans_le zz) nr mz room ratio (mul_nonneg ap.le (zero_le_one.trans zz)) (exp_log kk)
  have tail := Green39NewmanSliceTail.tail T (by omega : 0<k) (by omega : k<N) (by exact_mod_cast mp) (by omega : m≤N) small
  apply tail.trans
  rw [sub_eq_add_neg,exp_add]
  exact mul_le_mul extra (exp_le_exp.mpr (neg_le_neg pen)) (exp_nonneg _) (exp_nonneg _)

theorem subthreshold {β : ℝ} (bp : 0<β) (bo : β<1) :
    ∀ᶠ k : ℕ in atTop, ∀ (G : Type*) [Fintype G] [AddCommGroup G], (Fintype.card G).sqrt=k →
      ∀ T : Finset G, T.card ≤ ⌊β*k*log k⌋₊ → chance (fun A => A+T=univ) k ≤ 1/(k:ℝ) := by
  let a := (β+1)/2
  have ab : β<a := by dsimp [a];linarith
  have ao : a<1 := by dsimp [a];linarith
  have top : Tendsto (fun k : ℕ => log (k:ℝ)) atTop atTop := tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [uniform_tail bp ab ao,top.eventually (polynomial_domination (C:=6) (sub_pos.mpr ao) (by norm_num) 2),top.eventually_ge_atTop (1:ℝ),eventually_ge_atTop (1:ℕ)] with k rate dom zz pos
  intro G _ _ eq T cap
  apply (rate G eq T cap).trans
  have zp := zero_lt_one.trans_le zz
  have kk : (0:ℝ)<k := by exact_mod_cast (show 0<k by omega)
  have save : 6*log k ≤ exp ((1-a)*log k)/log k := (le_div_iff₀ zp).mpr (by nlinarith only [dom])
  calc
    _ ≤ exp (-log k) := exp_le_exp.mpr (by linarith only [save])
    _ = _ := by rw [exp_neg,exp_log kk,one_div]

#print axioms uniform_tail
#print axioms subthreshold

end Green39PrescribedCoverRates
