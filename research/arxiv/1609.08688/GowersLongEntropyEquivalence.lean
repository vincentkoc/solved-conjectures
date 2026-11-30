import GowersLongEntropyDefect
import GowersLongAlphabetEntropy
import GowersLongOriginalSupremum

/-! # Characterizing the original conjecture by weighted word tests -/

open Finset Real Filter
namespace Arxiv.«1609.08688».TypeClasses

/-- All finite words drawn from a two-increasing sequence must pass the joint and
marginal entropy test. Repetitions specify arbitrary nonnegative integer weights. -/
def AllWordTests : Prop :=
  ∀ {m n k : ℕ} (t : Fin m → Fin 3 → Fin n), (∀ a b, a < b → lt₂ (t a) (t b)) →
    ∀ v : Fin k → Fin m, entropyDefect t v ≤ 0

theorem original_implies_word_tests (hs : type_of% Arxiv.«1609.08688».maximalLength_le_strong) :
    AllWordTests := by
  intro m n k t ht v
  by_contra! h
  obtain ⟨r,hr⟩ := (eventual_counterexamples t ht v h).exists
  exact (not_lt_of_ge (hs _)) hr

private theorem uniform_size_bound {m n : ℕ} (t : Fin m → Fin 3 → Fin n)
    (ht : entropyDefect t (id : Fin m → Fin m) ≤ 0) : (m:ℝ) ≤ sqrt n ^ 3 := by
  by_cases mz : m = 0
  · subst m; simpa only [Nat.cast_zero] using pow_nonneg (sqrt_nonneg (n:ℝ)) 3
  have mp := Nat.pos_of_ne_zero mz
  have np : 0 < n := Nat.zero_lt_of_lt (t ⟨0,mp⟩ 0).isLt
  have mr : (0:ℝ) < m := by exact_mod_cast mp
  have nr : (0:ℝ) < n := by exact_mod_cast np
  have bound := sum_le_sum (s:=univ) (fun (j : Fin 3) _ => alphabet_bound (fun i => t i j) np)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at bound
  simp only [entropyDefect,uniform_mass,id_eq,mul_zero,sub_zero,logMass] at ht
  rw [log_div mr.ne' nr.ne'] at bound
  have compare : (m:ℝ)*(2*log m) ≤ m*(3*log n) := by linarith only [bound,ht]
  have logs := (mul_le_mul_iff_right₀ mr).mp compare
  have powers : (m:ℝ)^2 ≤ (n:ℝ)^3 := by
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    simpa only [Real.log_pow,Nat.cast_ofNat] using logs
  apply (sq_le_sq₀ mr.le (by positivity : 0 ≤ sqrt (n:ℝ)^3)).mp
  rw [← pow_mul,show 3*2=2*3 by decide,pow_mul,Real.sq_sqrt nr.le]
  exact powers

theorem original_iff_word_tests : (type_of% Arxiv.«1609.08688».maximalLength_le_strong) ↔
    AllWordTests :=
  ⟨original_implies_word_tests, fun h => original_of_ordered_bound
    (fun t ht => uniform_size_bound t (h t ht id))⟩

end Arxiv.«1609.08688».TypeClasses

#print axioms Arxiv.«1609.08688».TypeClasses.original_implies_word_tests
#print axioms Arxiv.«1609.08688».TypeClasses.original_iff_word_tests
