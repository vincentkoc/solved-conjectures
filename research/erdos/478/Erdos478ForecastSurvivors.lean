import Erdos478ForecastHistory

/-! # Surviving forecasts after a finite set of factorial-gap observations -/

namespace Erdos478.CollisionPatterns
open Finset Polynomial FrobeniusCounts FirstCollision BinaryGap
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Indices allow repeated forecasts and arbitrary side information selecting an index. -/
def surviving (P : ι → Forecast) (s : Finset ℕ) (x : ℕ → ℕ) : Finset ι :=
  univ.filter (fun i => errors s (P i) x=0)

/-- Number of surviving forecasts which give a specified answer at the next length. -/
def votes (P : ι → Forecast) (s : Finset ℕ) (x : ℕ → ℕ) (l : ℕ) (b : Bool) : ℕ :=
  ((surviving P s x).filter (fun i => P i l (history x l)=b)).card

theorem votes_partition (P : ι → Forecast) (s : Finset ℕ) (x : ℕ → ℕ) (l : ℕ) :
    votes P s x l true + votes P s x l false=(surviving P s x).card := by
  simpa only [votes,Bool.not_eq_true] using
    card_filter_add_card_filter_not (s:=surviving P s x) (fun i => P i l (history x l)=true)

theorem surviving_step (P : ι → Forecast) (s : Finset ℕ) (x : ℕ → ℕ) {l : ℕ} (hl : l∉s) :
    (surviving P (insert l s) x).card=votes P s x l (decide (0<x l)) := by
  unfold votes
  apply congrArg card
  ext i
  simp only [surviving,mem_filter,mem_univ,true_and,errors_insert s l hl]
  by_cases h : mistake (P i) x l
  · have ne : P i l (history x l) ≠ decide (0<x l) := by
      intro eq
      have := h
      simp [mistake,← eq] at this
    simp [h,ne]
  · have eq : P i l (history x l)=decide (0<x l) := by
      cases hb : P i l (history x l) <;> cases ha : decide (0<x l) <;> simp_all [mistake]
    simp [h,eq]

theorem votes_stable (K : Type*) [Field K] [Algebra ℚ K] (P : ι → Forecast)
    (s : Finset ℕ) {l : ℕ} (small : ∀ k∈s, 2≤k ∧ k<l)
    (n : LowerKernel K (Icc 2 (l-1))) (g : Aut K) (b : Bool) :
    votes P s (counts K (n.val*g)) l b=votes P s (counts K g) l b := by
  unfold votes
  apply congrArg card
  ext i
  simp only [mem_filter,surviving,mem_univ,true_and,errors_stable K s (P i) small n g,
    forecast_stable K (P i) l n g]

#print axioms votes_partition
#print axioms surviving_step
#print axioms votes_stable
end
end Erdos478.CollisionPatterns
