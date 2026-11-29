import Green51AllSixMatchings
import Mathlib.Tactic.Linarith

/-! # First and second incidence moments of the fifteen perfect matchings -/

open Finset Green51SixBlocks Green51MatchingFrequency
namespace Green51PartialMatchings

def factorEntry (b : Factor) (e : Edge) : ℤ := if e ∈ matching b then 1 else 0

def siteEntry (v : Site) (e : Edge) : ℤ := if v ∈ endpoints e then 1 else 0

def hits (H : Finset Edge) (b : Factor) : ℤ := ∑ e ∈ H, factorEntry b e

def degree (H : Finset Edge) (v : Site) : ℤ := ∑ e ∈ H, siteEntry v e

private theorem column : ∀ e : Edge,
    (∑ b, factorEntry b e) = 3 ∧ (∑ v, siteEntry v e) = 2 := by decide +kernel

/-- Distinct edges share exactly one matching or one endpoint. -/
theorem pair_incidence : ∀ e f : Edge,
    (∑ b, factorEntry b e * factorEntry b f) + (∑ v, siteEntry v e * siteEntry v f) =
      (if e = f then 5 else 1) := by decide +kernel

theorem totals (H : Finset Edge) :
    (∑ b, hits H b) = 3 * H.card ∧ (∑ v, degree H v) = 2 * H.card := by
  constructor
  · unfold hits
    rw [sum_comm]
    simp [fun e => (column e).1, mul_comm]
  · unfold degree
    rw [sum_comm]
    simp [fun e => (column e).2, mul_comm]

private theorem expand_square {ι : Type*} [Fintype ι] (H : Finset Edge) (f : ι → Edge → ℤ) :
    (∑ b, (∑ e ∈ H, f b e)^2) = ∑ e ∈ H, ∑ j ∈ H, ∑ b, f b e * f b j := by
  simp_rw [pow_two, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun e _ => sum_comm

theorem squares (H : Finset Edge) :
    (∑ b, (hits H b)^2) + (∑ v, (degree H v)^2) = (H.card : ℤ)^2 + 4 * H.card := by
  unfold hits degree
  rw [expand_square, expand_square, ← sum_add_distrib]
  have row (e : Edge) (he : e ∈ H) :
      (∑ j ∈ H, if e = j then (5:ℤ) else 1) = H.card + 4 := by
    have split (j : Edge) : (if e = j then (5:ℤ) else 1) = (if j = e then 4 else 0) + 1 := by
      by_cases h : e = j <;> simp [h, Ne.symm]
    simp [split, sum_add_distrib, he, add_comm]
  simp_rw [← sum_add_distrib, pair_incidence]
  rw [sum_congr rfl row]
  simp
  ring

theorem degree_bounds (H : Finset Edge) :
    2 * (H.card : ℤ) ≤ ∑ v, (degree H v)^2 ∧
    6 * (H.card : ℤ) - 12 ≤ ∑ v, (degree H v)^2 := by
  have nonneg (v : Site) : 0 ≤ degree H v := sum_nonneg fun e _ => by
    unfold siteEntry
    split <;> decide
  have first (v : Site) : degree H v ≤ (degree H v)^2 := by
    have h := nonneg v
    by_cases e : degree H v = 0
    · simp [e]
    · have one : 1 ≤ degree H v := by omega
      nlinarith [mul_nonneg h (sub_nonneg.mpr one)]
  have second (v : Site) : 3 * degree H v - 2 ≤ (degree H v)^2 := by
    by_cases h : degree H v ≤ 1
    · nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 2 - degree H v by omega)]
    · nlinarith [mul_nonneg (show 0 ≤ degree H v - 1 by omega) (show 0 ≤ degree H v - 2 by omega)]
  have h := sum_le_sum fun v (_ : v ∈ (univ : Finset Site)) => second v
  rw [sum_sub_distrib, ← mul_sum, (totals H).2] at h
  norm_num [Site] at h
  exact ⟨(totals H).2 ▸ sum_le_sum (fun v _ => first v), by linarith⟩

end Green51PartialMatchings
#print axioms Green51PartialMatchings.factorEntry
#print axioms Green51PartialMatchings.siteEntry
#print axioms Green51PartialMatchings.hits
#print axioms Green51PartialMatchings.degree
#print axioms Green51PartialMatchings.pair_incidence
#print axioms Green51PartialMatchings.totals
#print axioms Green51PartialMatchings.squares
#print axioms Green51PartialMatchings.degree_bounds
