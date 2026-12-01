import Erdos722CoordinateDegreeDistribution
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-! Exact distribution of extension degrees of a single additional coordinate. -/
namespace Erdos722.SublineInterpolation
open Finset
open scoped Classical
variable {K : Type*} [Field K] [Fintype K]

theorem degree_histogram (A : Set K) {e : ℕ} (dv : e∣Module.finrank (Subfield.closure A) K) :
    ((univ.filter fun x : K ↦ nextDegree A x=e).card : ℤ)=
      ∑ u ∈ e.divisorsAntidiagonal, ArithmeticFunction.moebius u.1*(Nat.card (Subfield.closure A) : ℤ)^u.2 := by
  let n := Module.finrank (Subfield.closure A) K
  let c := fun j ↦ ((univ.filter fun x : K ↦ nextDegree A x=j).card : ℤ)
  let g := fun h : ℕ ↦ (Nat.card (Subfield.closure A) : ℤ)^h
  have cumul (h : ℕ) (pos : 0<h) (div : h∣n) : ∑ j ∈ h.divisors,c j=g h := by
    have counts := sum_card_fiberwise_eq_card_filter (univ : Finset K) h.divisors (nextDegree A)
    have pred (x : K) : nextDegree A x∈h.divisors ↔ nextDegree A x∣h :=
      ⟨fun hx ↦ (Nat.mem_divisors.mp hx).1,fun hx ↦ Nat.mem_divisors.mpr ⟨hx,pos.ne'⟩⟩
    simp_rw [pred] at counts
    have natEq := counts.trans (next_degree_cumulative A div)
    dsimp only [c,g]
    exact_mod_cast natEq
  exact ((ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq_on (f:=c) (g:=g)
    {j | j∣n} (fun _ _ hd hs ↦ dvd_trans hd hs)).mp cumul e
    (Nat.pos_of_dvd_of_pos dv Module.finrank_pos) dv).symm

theorem degree_histogram_outside (A : Set K) {e : ℕ} (he : ¬e∣Module.finrank (Subfield.closure A) K) :
    (univ.filter fun x : K ↦ nextDegree A x=e)=∅ := by
  apply filter_eq_empty_iff.mpr
  intro x _ eq
  exact he (eq ▸ next_degree_dvd A x)

#print axioms degree_histogram
#print axioms degree_histogram_outside
end Erdos722.SublineInterpolation
