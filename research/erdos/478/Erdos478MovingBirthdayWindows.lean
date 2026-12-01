import Erdos478FactorialIntrinsicTails
import Mathlib.Topology.Sequences

open Finset Filter
open Set (Ioi Iio)
open scoped Topology Classical

namespace Erdos478.FiberLogSurvival
open Erdos478.BirthdayBounds

noncomputable def lowerCurve (t : ℝ) : ℝ := Real.exp (-(t^2)/2)
noncomputable def upperCurve (t : ℝ) : ℝ := (1+t)*Real.exp (-t)

theorem continuous_lower : Continuous lowerCurve := by unfold lowerCurve;fun_prop
theorem continuous_upper : Continuous upperCurve := by unfold upperCurve;fun_prop

theorem tail_unit (p : ℕ) (t : ℝ) : 0 ≤ tail p t ∧ tail p t ≤ 1 := by
  by_cases fit : intrinsicSize p t ≤ (Ico 1 p).card
  · exact survival_unit _ _ fit
  · have zero := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge fit)
    simp only [Nat.card_Ico] at zero
    simp [tail,factorialSurvival,survival,zero]

theorem tail_decreasing (p : ℕ) : Antitone (tail p) := by
  intro a b ab
  have nn : 0 ≤ mesh p := by unfold mesh;positivity
  have le : intrinsicSize p a ≤ intrinsicSize p b := Nat.floor_mono (div_le_div_of_nonneg_right ab nn)
  by_cases fit : intrinsicSize p b ≤ (Ico 1 p).card
  · exact survival_antitone _ _ le fit
  · have eq : tail p b = 0 := by
      have zero := Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge fit)
      simp only [Nat.card_Ico] at zero
      simp [tail,factorialSurvival,survival,zero]
    rw [eq]
    exact (tail_unit p a).1

theorem moving_tail (p : ℕ → ℕ) (z : ℕ → ℝ) {s l u : ℝ} (ps : 0 < s)
    (prime : ∀ᶠ n in atTop, (p n).Prime) (grow : Tendsto p atTop atTop)
    (many : Tendsto (fun n => factorialMass (p n)) atTop atTop) (hz : Tendsto z atTop (𝓝 s))
    (lo : l < lowerCurve s) (hi : upperCurve s < u) :
    ∀ᶠ n in atTop, l < tail (p n) (z n) ∧ tail (p n) (z n) < u := by
  have rightL : Tendsto lowerCurve (𝓝[>] s) (𝓝 (lowerCurve s)) :=
    (continuous_lower.tendsto s).mono_left nhdsWithin_le_nhds
  have leftU : Tendsto upperCurve (𝓝[<] s) (𝓝 (upperCurve s)) :=
    (continuous_upper.tendsto s).mono_left nhdsWithin_le_nhds
  have leftId : Tendsto id (𝓝[<] s) (𝓝 s) := tendsto_id.mono_left nhdsWithin_le_nhds
  have rv : ∀ᶠ v : ℝ in 𝓝[>] s, s < v := self_mem_nhdsWithin
  have lw : ∀ᶠ w : ℝ in 𝓝[<] s, w < s := self_mem_nhdsWithin
  obtain ⟨v,sv,lv⟩ := (rv.and (rightL.eventually_const_lt lo)).exists
  obtain ⟨w,ws,hw,wu⟩ := (lw.and
    ((leftId.eventually_const_lt ps).and (leftU.eventually_lt_const hi))).exists
  have lfreq := factorial_envelopes p (ps.trans sv) prime grow many lv
    (show upperCurve v < upperCurve v + 1 by linarith)
  have ufreq := factorial_envelopes p hw prime grow many (show lowerCurve w-1 < lowerCurve w by linarith) wu
  filter_upwards [lfreq,ufreq,hz.eventually_lt_const sv,hz.eventually_const_lt ws] with n hL hU below above
  exact ⟨hL.1.trans_le (tail_decreasing _ below.le),(tail_decreasing _ above.le).trans_lt hU.2⟩

end Erdos478.FiberLogSurvival

#print axioms Erdos478.FiberLogSurvival.tail_decreasing
#print axioms Erdos478.FiberLogSurvival.moving_tail
