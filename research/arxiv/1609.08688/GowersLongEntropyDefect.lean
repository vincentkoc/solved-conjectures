import GowersLongCenteredProducts
import GowersLongRepeatedWords
import GowersLongFactorialObstruction

/-! # The limiting obstruction from the three coordinate distributions -/

open Filter Finset Real
open scoped Topology
namespace Arxiv.«1609.08688».TypeClasses

noncomputable def entropyDefect {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] {k : ℕ} (t : A → Fin 3 → B) (v : Fin k → A) : ℝ :=
  (∑ j, massSum (occurrences (fun i => t (v i) j))) - logMass k - 2*massSum (occurrences v)

noncomputable def logGap {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] {k : ℕ} (t : A → Fin 3 → B) (v : Fin k → A) (r : ℕ) : ℝ :=
  ((∑ j, log (factorProduct (occurrences (fun i => t (v i) j)) r : ℝ)) -
    log ((k*r).factorial : ℝ) - 2*log (factorProduct (occurrences v) r : ℝ))/r

theorem gap_limit {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {k : ℕ} (t : A → Fin 3 → B) (v : Fin k → A) :
    Tendsto (logGap t v) atTop (𝓝 (entropyDefect t v)) := by
  let d (j : Fin 3) := occurrences (fun i => t (v i) j)
  have each (j : Fin 3) := centered_product (d j)
  have sum := tendsto_finsetSum univ (fun j _ => each j)
  have h := (sum.sub (centered_factorial k)).sub ((centered_product (occurrences v)).const_mul 2)
  apply h.congr'
  filter_upwards with r
  dsimp [logGap,d]
  simp only [total_occurrences,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    sub_div,sum_div,mul_div_assoc]
  ring

theorem replicated_gap_pos {A B : Type*} [Fintype A] [Fintype B] [LinearOrder A] [LinearOrder B]
    {k : ℕ} (t : A → Fin 3 → B) (v : Fin k → A) (h : 0 < entropyDefect t v) :
    ∀ᶠ r : ℕ in atTop, (k*r).factorial * multiplicityFactor (repeatWord r v)^2 <
      ∏ j, multiplicityFactor (fun i => t (repeatWord r v i) j) := by
  filter_upwards [(gap_limit t v).eventually_const_lt h,eventually_gt_atTop (0:ℕ)] with r hr rp
  have lhs : 0 < factorProduct (occurrences v) r := factorProduct_pos _ _
  let D j := factorProduct (occurrences (fun i => t (v i) j)) r
  have dp (j : Fin 3) : 0 < D j := factorProduct_pos _ _
  have hz : 0 < (r:ℝ) := by exact_mod_cast rp
  change 0 < ((∑ j, log (D j:ℝ))-log ((k*r).factorial:ℝ)-
    2*log (factorProduct (occurrences v) r:ℝ))/r at hr
  have hl := (div_pos_iff_of_pos_right hz).mp hr
  change (k*r).factorial * multiplicityFactor (repeatWord r v)^2 <
    ∏ j, multiplicityFactor (repeatWord r (fun i => t (v i) j))
  simp only [repeated_factor]
  change (k*r).factorial * (factorProduct (occurrences v) r)^2 < ∏ j, D j
  have realGoal : (((k*r).factorial:ℝ) * (factorProduct (occurrences v) r:ℝ)^2) <
      ∏ j, (D j:ℝ) := by
    apply lt_of_not_ge
    intro bad
    have prodPos : 0 < ∏ j, (D j:ℝ) := prod_pos fun j _ => by exact_mod_cast dp j
    have hlog := Real.log_le_log prodPos bad
    rw [Real.log_prod (fun j _ => (show (0:ℝ) < D j by exact_mod_cast dp j).ne'),
      Real.log_mul (by positivity) (by positivity),Real.log_pow] at hlog
    norm_num only [Nat.cast_ofNat] at hlog
    linarith only [hl,hlog]
  exact_mod_cast realGoal

theorem eventual_counterexamples {A B : Type*} [Fintype A] [Fintype B] [LinearOrder A]
    [LinearOrder B] {k : ℕ} (t : A → Fin 3 → B) (ht : ∀ a b, a < b → lt₂ (t a) (t b))
    (v : Fin k → A) (h : 0 < entropyDefect t v) :
    ∀ᶠ r : ℕ in atTop, let N := typeModulus t (repeatWord r v)
      Real.sqrt N ^ 3 < maximalLength N := by
  filter_upwards [replicated_gap_pos t v h] with r hr
  exact factorial_obstruction t ht (repeatWord r v) hr

end Arxiv.«1609.08688».TypeClasses

#print axioms Arxiv.«1609.08688».TypeClasses.gap_limit
#print axioms Arxiv.«1609.08688».TypeClasses.replicated_gap_pos
#print axioms Arxiv.«1609.08688».TypeClasses.eventual_counterexamples
