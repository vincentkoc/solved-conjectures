import GowersLongIntegerWeights
import GowersLongEntropyDefect
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-! # Homogeneity and continuity of the joint and marginal entropy difference -/

open Finset Real
namespace Arxiv.«1609.08688».TypeClasses

noncomputable def weightedMass {A : Type*} [Fintype A] (w : A → ℝ) :=
  ∑ a, w a * log (w a)

noncomputable def weightedDefect {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (t : A → Fin 3 → B) (w : A → ℝ) : ℝ :=
  (∑ j, weightedMass (marginalSum (fun a => t a j) w)) -
    (∑ a, w a)*log (∑ a, w a) - 2*weightedMass w

theorem weighted_continuous {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (t : A → Fin 3 → B) : Continuous (weightedDefect t) := by
  let W (s : Finset A) : Continuous (fun w : A → ℝ => ∑ a ∈ s, w a) :=
    continuous_finsetSum _ fun a _ => continuous_apply a
  have marg (j : Fin 3) (b : B) : Continuous
      (fun w : A → ℝ => marginalSum (fun a => t a j) w b) := W _
  have coord (j : Fin 3) : Continuous
      (fun w : A → ℝ => weightedMass (marginalSum (fun a => t a j) w)) :=
    continuous_finsetSum _ (fun b _ => (marg j b).mul_log)
  exact ((continuous_finsetSum _ (fun j _ => coord j)).sub (W univ).mul_log).sub
    (continuous_const.mul (continuous_finsetSum _ fun a _ => (continuous_apply a).mul_log))

private theorem scaled_term (c x : ℝ) :
    (c*x)*log (c*x) = c*(x*log x)+(c*log c)*x := by
  by_cases hc : c=0
  · simp [hc]
  by_cases hx : x=0
  · simp [hx]
  rw [log_mul hc hx];ring

private theorem scaled_mass {A : Type*} [Fintype A] (c : ℝ) (w : A → ℝ) :
    weightedMass (fun a => c*w a) = c*weightedMass w+(c*log c)*(∑ a, w a) := by
  simp only [weightedMass,scaled_term,sum_add_distrib,mul_sum]

theorem weighted_homogeneous {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (t : A → Fin 3 → B) (c : ℝ) (w : A → ℝ) :
    weightedDefect t (fun a => c*w a) = c*weightedDefect t w := by
  have marg (j : Fin 3) : marginalSum (fun a => t a j) (fun a => c*w a) =
      fun b => c*marginalSum (fun a => t a j) w b := by
    funext b; simp only [marginalSum,mul_sum]
  simp only [weightedDefect,marg,scaled_mass,← mul_sum,scaled_term,sum_marginal,sum_add_distrib,
    sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
  ring

theorem word_defect_eq {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {k : ℕ} (t : A → Fin 3 → B) (v : Fin k → A) :
    entropyDefect t v = weightedDefect t (fun a => (occurrences v a:ℝ)) := by
  have total : (∑ a, (occurrences v a:ℝ)) = (k:ℝ) := by exact_mod_cast total_occurrences v
  have proj (j : Fin 3) (b : B) : occurrences (fun i => t (v i) j) b =
      marginalSum (fun a => t a j) (occurrences v) b := marginal_occurrences v (fun a => t a j) b
  simp only [entropyDefect,weightedDefect,massSum,weightedMass,total,logMass,proj,marginalSum,Nat.cast_sum]

end Arxiv.«1609.08688».TypeClasses

#print axioms Arxiv.«1609.08688».TypeClasses.weighted_continuous
#print axioms Arxiv.«1609.08688».TypeClasses.weighted_homogeneous
#print axioms Arxiv.«1609.08688».TypeClasses.word_defect_eq
