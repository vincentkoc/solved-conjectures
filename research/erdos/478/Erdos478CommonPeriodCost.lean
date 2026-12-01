import Erdos478EffectiveCongruencePrimes

/-! The original double-logarithmic cutoff permits one common gap list for
all congruence moduli in the exponential budget. -/
namespace Erdos478.CyclotomicWitness
open Real Filter Finset EffectiveResolvent ReflectedOrbit TrimmedSchur
open scoped Classical

theorem abundant_moduli (d N : ℕ) (hd : 0 < d) {ε : ℝ} (hε : 0<ε) :
    ∀ᶠ X : ℕ in atTop, let T := log (log X)
      0<log T ∧ ∃ n≥N, 300*d≤n ∧
        4*T ≤ (n:ℝ)*(n+1)*(log T-log (log T)+log 16-3+4*log 2/d+ε) ∧
        ∀ h : ℕ, 1 < h → h ≤ 2^(periodBudget n d) →
          2^(2^(periodBudget n d)) < ((range (X+1)).filter (Witness n h)).card := by
  let δ := ε/4
  have pos : 0<δ := by dsimp [δ]; positivity
  let c := 2*log 2-3+4*log 2/d+3*δ
  obtain ⟨B,inv⟩ := invert_four c δ pos
  obtain ⟨K,hK⟩ := eventually_atTop.mp (four_successor_cost d pos)
  let M := max (max K N) (300*d)
  filter_upwards [eventually_ge_atTop (linearCeiling M (witnessBudget M d)),eventually_ge_atTop 2,
    loglog_tends.eventually_gt_atTop 0,(tendsto_log_atTop.comp loglog_tends).eventually_ge_atTop (max B 1)]
    with X lower hx tp big
  let T := log (log X)
  change 0<T at tp
  change max B 1≤log T at big
  obtain ⟨n,hn,left,right⟩ := TrimmedSchur.bracket d M X lower
  have nK := ((le_max_left K N).trans (le_max_left ..)).trans hn
  have nN := ((le_max_right K N).trans (le_max_left ..)).trans hn
  have nlarge : 300*d≤n := (le_max_right ..).trans hn
  have np : 0<n := by omega
  have fpos : 0<(n:ℝ)*(n+1) := by exact mul_pos (Nat.cast_pos.mpr np) (by positivity)
  have raw := hK n nK X (by omega) right.le
  have high := inv ((n:ℝ)*(n+1)) T fpos tp ((le_max_left ..).trans big) raw
  refine ⟨zero_lt_one.trans_le ((le_max_right ..).trans big),n,nN,nlarge,?_,simultaneous_counts hd nlarge left⟩
  apply high.trans_eq
  dsimp [c,δ]
  rw [log_sixteen]
  ring

theorem first_exponential {Q d : ℕ} (hd : 0 < d) (hq : 2*d≤Q) :
    exp ((2*(Q:ℝ))/(16*d)) ≤ (2:ℝ)^(Q/d) := by
  have h := log_le_log (exp_pos _) (count_exponential hd hq)
  rw [log_exp,log_pow] at h
  push_cast at h
  have two : log 2≤1 := by linarith [log_le_sub_one_of_pos (by norm_num : 0<(2:ℝ))]
  exact h.trans (by simpa using mul_le_mul_of_nonneg_left two (by positivity : 0≤(2:ℝ)^(Q/d)))

#print axioms abundant_moduli
#print axioms first_exponential
end Erdos478.CyclotomicWitness
