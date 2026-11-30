import GowersLongEntropyDefect

/-! # Exponential rates of the joint and marginal word classes -/

open Finset Filter Real
open scoped Topology
namespace Arxiv.«1609.08688».TypeClasses

/-- Word entropy multiplied by its total integer mass. -/
noncomputable def wordEntropy {A : Type*} [Fintype A] [DecidableEq A] {k : ℕ}
    (v : Fin k → A) : ℝ := logMass k - massSum (occurrences v)

private theorem class_pos {A : Type*} {k : ℕ} (v : Fin k → A) : 0 < (wordClass v).card :=
  card_pos.mpr ⟨(wordOfPerm v 1).val,(wordOfPerm v 1).property⟩

theorem class_log_rate {A : Type*} [Fintype A] [DecidableEq A] {k : ℕ} (v : Fin k → A) :
    Tendsto (fun r : ℕ => log ((wordClass (repeatWord r v)).card:ℝ)/r)
      atTop (𝓝 (wordEntropy v)) := by
  have h := (centered_factorial k).sub (centered_product (occurrences v))
  apply h.congr'
  filter_upwards with r
  have ct := class_count (repeatWord r v)
  rw [repeated_factor] at ct
  have prod : ((wordClass (repeatWord r v)).card:ℝ)*(factorProduct (occurrences v) r:ℝ) =
      ((k*r).factorial:ℝ) := by exact_mod_cast ct
  have lc := congrArg log prod
  rw [log_mul (by exact_mod_cast (class_pos _).ne') (by exact_mod_cast (factorProduct_pos _ _).ne')] at lc
  rw [total_occurrences,← lc,add_div]
  ring

noncomputable def marginalEntropy {A B : Type*} [Fintype B] [DecidableEq B] {k : ℕ}
    (t : A → Fin 3 → B) (v : Fin k → A) := ∑ j, wordEntropy (fun i => t (v i) j)

theorem box_log_rate {A B : Type*} [Fintype B] [LinearOrder B] {k : ℕ}
    (t : A → Fin 3 → B) (v : Fin k → A) :
    Tendsto (fun r : ℕ => log (typeModulus t (repeatWord r v):ℝ)/r)
      atTop (𝓝 (marginalEntropy t v)) := by
  apply (tendsto_finsetSum univ (fun j _ => class_log_rate (fun i => t (v i) j))).congr'
  filter_upwards with r
  let C j := (wordClass (repeatWord r (fun i => t (v i) j))).card
  have cp (j : Fin 3) (_ : j ∈ (univ : Finset (Fin 3))) : (C j:ℝ) ≠ 0 := by exact_mod_cast (class_pos _).ne'
  change (∑ j, log (C j:ℝ)/r) = log ((∏ j, C j:ℕ):ℝ)/r
  rw [Nat.cast_prod,log_prod cp,sum_div]

theorem exponent_witness {A B : Type*} [Fintype A] [Fintype B] [LinearOrder A] [LinearOrder B]
    {k : ℕ} (t : A → Fin 3 → B) (ht : ∀ a b, a < b → lt₂ (t a) (t b))
    (v : Fin k → A) (e : ℝ) (h : e*marginalEntropy t v < 3*wordEntropy v) :
    ∀ᶠ r : ℕ in atTop, let N := typeModulus t (repeatWord r v)
      (N:ℝ)^e < maximalLength N := by
  have ev := Filter.Tendsto.eventually_lt ((box_log_rate t v).const_mul e)
    ((class_log_rate v).const_mul 3) h
  filter_upwards [ev,eventually_gt_atTop (0:ℕ)] with r hr rp
  let N := typeModulus t (repeatWord r v)
  let C := (wordClass (repeatWord r v)).card
  have np : 0 < N := prod_pos fun _ _ => class_pos _
  have cp : 0 < C := class_pos _
  have np' : (0:ℝ) < N := by exact_mod_cast np
  have cp' : (0:ℝ) < C := by exact_mod_cast cp
  change e*(log (N:ℝ)/r) < 3*(log (C:ℝ)/r) at hr
  rw [← mul_div_assoc,← mul_div_assoc,div_lt_div_iff_of_pos_right (by exact_mod_cast rp : (0:ℝ)<r)] at hr
  have strict : (N:ℝ)^e < (C:ℝ)^3 := by
    apply (Real.log_lt_log_iff (Real.rpow_pos_of_pos np' _) (pow_pos cp' 3)).mp
    simpa only [Real.log_rpow np',Real.log_pow,Nat.cast_ofNat] using hr
  exact strict.trans_le (by exact_mod_cast permuted_word_bound t ht (repeatWord r v))

end Arxiv.«1609.08688».TypeClasses

#print axioms Arxiv.«1609.08688».TypeClasses.class_log_rate
#print axioms Arxiv.«1609.08688».TypeClasses.box_log_rate
#print axioms Arxiv.«1609.08688».TypeClasses.exponent_witness
