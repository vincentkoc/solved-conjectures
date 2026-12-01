import CurlingFiniteTraceEvents
import Mathlib.Analysis.SpecificLimits.Basic

/-! Uniform geometric error for every event in a bounded portion of the actual trajectory. -/

set_option pp.fullNames true

namespace Arxiv.«0912.2382».PrefixLaws

open Finset Filter
open scoped Topology

theorem geometric_count {q : ℕ} (hq : 2 ≤ q) (d : ℕ) :
    (∑ j ∈ range (d+1), q^j) ≤ 2*q^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [sum_range_succ,pow_succ]
    have h := Nat.mul_le_mul_left (q^d) hq
    omega

theorem probability_step {A : Finset ℤ} (hq : 2 ≤ A.card) {n T j : ℕ}
    (hn : 1 ≤ n) (hj : 2*j+T ≤ n+1) (P : (Fin T → ℕ) → Prop) :
    |eventProbability A (n+1) T P-eventProbability A n T P| ≤ 2/(2:ℝ)^j := by
  have ht : T ≤ n+1 := by omega
  let d := (n+1+T)/2
  have dj : d+j ≤ n+1 := by dsimp [d]; omega
  have bound := (vulnerable_bound (A:=A) (N:=n+1) (by omega) ht).trans (geometric_count hq d)
  have gap := event_count_gap A n T P
  have cap : |((eventWords A (n+1) T P).card:ℝ) - A.card*((eventWords A n T P).card:ℝ)| ≤
      2*(A.card:ℝ)^d := gap.trans (by exact_mod_cast bound)
  have qa : 0 < (A.card:ℝ) := by exact_mod_cast (show 0<A.card by omega)
  have powers : (A.card:ℝ)^d*(2:ℝ)^j ≤ (A.card:ℝ)^(n+1) := by
    exact_mod_cast (show A.card^d*2^j ≤ A.card^(n+1) from
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq j)).trans
        (by rw [←pow_add];exact Nat.pow_le_pow_right (by omega) dj))
  have eq : eventProbability A (n+1) T P-eventProbability A n T P =
      (((eventWords A (n+1) T P).card:ℝ) - A.card*((eventWords A n T P).card:ℝ))/(A.card:ℝ)^(n+1) := by
    unfold eventProbability
    rw [pow_succ]
    field_simp
  rw [eq,abs_div,abs_of_pos (pow_pos qa _),div_le_div_iff₀ (pow_pos qa _) (by positivity)]
  have m := mul_le_mul_of_nonneg_right cap (show (0:ℝ) ≤ 2^j by positivity)
  linarith only [m,show 2*((A.card:ℝ)^d*2^j) ≤ 2*(A.card:ℝ)^(n+1) from by linarith only [powers],
    show 2*((A.card:ℝ)^d*(2:ℝ)^j) = 2*(A.card:ℝ)^d*2^j by ring]

theorem even_limit {A : Finset ℤ} (hq : 2 ≤ A.card) (T : ℕ) (P : (Fin T → ℕ) → Prop) :
    ∃ a : ℝ, ∀ j : ℕ, |eventProbability A (T+2+2*j) T P - a| ≤ 8/(2:ℝ)^j := by
  let f (j : ℕ) := eventProbability A (T+2+2*j) T P
  have step (j : ℕ) : dist (f j) (f (j+1)) ≤ (8/2)/(2:ℝ)^j := by
    let n := T+2+2*j
    have one := probability_step hq (n:=n) (j:=j) (by dsimp [n];omega) (by dsimp [n];omega) P
    have two := probability_step hq (n:=n+1) (j:=j) (by omega) (by dsimp [n];omega) P
    have eq : f (j+1) = eventProbability A (n+1+1) T P := by
      dsimp [f,n];congr 1
    rw [eq]
    calc
      _ ≤ dist (f j) (eventProbability A (n+1) T P) + dist (eventProbability A (n+1) T P) (eventProbability A (n+1+1) T P) := dist_triangle ..
      _ = |eventProbability A (n+1) T P - eventProbability A n T P| +
          |eventProbability A (n+1+1) T P - eventProbability A (n+1) T P| :=
        by rw [dist_comm (f j) (eventProbability A (n+1) T P),dist_comm (eventProbability A (n+1) T P) (eventProbability A (n+1+1) T P)]; rfl
      _ ≤ _ := (add_le_add one two).trans (by ring_nf; exact le_rfl)
  obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two step)
  exact ⟨a,fun j => dist_le_of_le_geometric_two_of_tendsto step ha j⟩

#print axioms Arxiv.«0912.2382».PrefixLaws.geometric_count
#print axioms Arxiv.«0912.2382».PrefixLaws.probability_step
#print axioms Arxiv.«0912.2382».PrefixLaws.even_limit

end Arxiv.«0912.2382».PrefixLaws
