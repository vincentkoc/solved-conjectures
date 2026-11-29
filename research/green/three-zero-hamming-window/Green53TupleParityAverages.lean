import Green53QuotientStarAvoidance

/-! # The even-parity section of a radius-two binary cap -/

open scoped Pointwise

open Finset Green53BasisHoles Green53PairedComplements Green53MedianAffineBlocking Green53MedianQuotientThreshold
namespace Green53ThreeZeroHammingWindow
open scoped Classical
local notation "F" => ZMod 2

def parity_form (n : ℕ) : Form n := ∑ j : Fin n, LinearMap.proj j

theorem parity_unit {n : ℕ} (j : Fin n) : parity_form n (unit_word j)=1 := by
  simp [parity_form,LinearMap.sum_apply,unit_word,Pi.single_apply]

theorem parity_count {n : ℕ} (x : Cube n) : parity_form n x+(zeros x).card=(n:F) := by
  classical
  have one (j : Fin n) : x j+(if x j=0 then (1:F) else 0)=1 := by
    rcases (show ∀ t:F,t=0 ∨ t=1 from by decide) (x j) with h|h <;> simp [h]
  have h := sum_congr (s₁:=(univ:Finset (Fin n))) rfl (fun j _ => one j)
  simpa [parity_form,LinearMap.sum_apply,zeros,sum_add_distrib,sum_boole] using h

theorem even_cap {n : ℕ} (odd : n%2=1) {x : Cube n} (ev : parity_form n x=0)
    (few : (zeros x).card≤2) : ∃ j,x=1+unit_word j := by
  have h := parity_count x
  have no : (n:F)=1 := (ZMod.natCast_eq_natCast_iff n 1 2).mpr (by simpa [Nat.ModEq] using odd)
  rw [ev,zero_add,no] at h
  have eq : (zeros x).card=1 := by
    generalize (zeros x).card=v at h few ⊢
    interval_cases v <;> norm_num at *
    exact (by decide : (2:F)≠1) h
  rcases small_zero_word x eq.le with all|hit
  · subst x
    simp [zeros] at eq
  · exact hit

def chart_parities {K n : ℕ} (b : Fin K→Frame n) : Cube n →ₗ[F] Cube K :=
  LinearMap.pi fun i => (parity_form n).comp (b i).toLinearMap

noncomputable def survivors {K n : ℕ} (b : Fin K→Frame n) (i : Fin K) :=
  univ.filter fun j : Fin n => chart_parities b ((b i).symm (1+unit_word j))=0

end Green53ThreeZeroHammingWindow

#print axioms Green53ThreeZeroHammingWindow.parity_form
#print axioms Green53ThreeZeroHammingWindow.parity_unit
#print axioms Green53ThreeZeroHammingWindow.parity_count
#print axioms Green53ThreeZeroHammingWindow.even_cap
#print axioms Green53ThreeZeroHammingWindow.chart_parities
#print axioms Green53ThreeZeroHammingWindow.survivors
