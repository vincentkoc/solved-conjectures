import Erdos478SmoothedPopulationBias
import Erdos478SmoothedScoreInfluence

/-! Recalibrating a score at a virtual retention rate estimates the
generating function of a population fiber from the original observations. -/
namespace Erdos478.MultiplicitySamples
open BinomialReadout

theorem compose_trials (t r : ℝ) (n : ℕ) (f : ℕ → ℝ) :
    trials t n (fun j ↦ trials r j f)=trials (t*r) n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [trials,trials,ih]
    have step : (fun j : ℕ ↦ trials r (j+1) f)=
        (fun j ↦ (1-r)*trials r j f+r*trials r j (fun h ↦ f (h+1))) := rfl
    rw [step,trials_add,trials_mul,trials_mul,ih,ih]
    ring

theorem trials_le_cap {t : ℝ} (lo : 0≤t) (hi : t≤1) (n : ℕ) (f : ℕ → ℝ) (b : ℝ)
    (cap : ∀ j≤n,f j≤b) : trials t n f≤b := by
  induction n generalizing f with
  | zero => exact cap 0 le_rfl
  | succ n ih =>
    rw [trials]
    have h := add_le_add (mul_le_mul_of_nonneg_left (ih f (fun j hj ↦ cap j (by omega))) (sub_nonneg.mpr hi))
      (mul_le_mul_of_nonneg_left (ih (fun j ↦ f (j+1)) (fun j hj ↦ cap (j+1) (by omega))) lo)
    linarith

theorem hit_mean (t : ℝ) (n : ℕ) : trials t n (fun j ↦ 1-(0:ℝ)^j)=1-(1-t)^n := by
  rw [trials_sub,trials_const,trials_geom];simp

theorem single_fiber_transform {t r : ℝ} (lo : 0≤t) (hi : t≤1) (pos : 0<r) (cap : r≤1) (k n : ℕ) :
    |trials (t*r) n (score r k)-(1-(1-t)^n)|≤(1-r)^(k+1)*n := by
  rw [←compose_trials,←hit_mean,←trials_sub]
  apply (trials_abs lo hi n _).trans
  apply trials_le_cap lo hi
  intro j hj
  rcases j with _|j
  · simp only [trials,score_zero,pow_zero,sub_self,abs_zero];positivity
  · have h := fiber_bias pos cap k (Nat.succ_pos j)
    simp only [zero_pow (Nat.succ_ne_zero j),sub_zero]
    have root : Real.sqrt (j+1:ℕ)≤n := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨Nat.cast_nonneg _,?_⟩
      have le : ((j+1:ℕ):ℝ)≤n := by exact_mod_cast hj
      have one : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
      exact le.trans (by nlinarith [mul_nonneg (show 0≤(n:ℝ) by positivity) (sub_nonneg.mpr one)])
    exact h.trans (mul_le_mul_of_nonneg_left root (pow_nonneg (sub_nonneg.mpr cap) _))

end Erdos478.MultiplicitySamples

#print axioms Erdos478.MultiplicitySamples.compose_trials
#print axioms Erdos478.MultiplicitySamples.trials_le_cap
#print axioms Erdos478.MultiplicitySamples.hit_mean
#print axioms Erdos478.MultiplicitySamples.single_fiber_transform
