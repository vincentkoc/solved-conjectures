import Erdos478AdaptiveGapChoices

/-! # Errors of forecasts based on every previous factorial-gap count -/

namespace Erdos478.CollisionPatterns
open Finset Polynomial FrobeniusCounts FirstCollision BinaryGap
open scoped Classical
noncomputable section

abbrev Forecast := ℕ → (ℕ → ℕ) → Bool

/-- The available history includes the counts at all smaller lengths starting at two. -/
def history (x : ℕ → ℕ) (l k : ℕ) : ℕ := if 2≤k ∧ k<l then x k else 0

def mistake (P : Forecast) (x : ℕ → ℕ) (l : ℕ) : Prop :=
  decide (0<x l)= !(P l (history x l))

def errors (s : Finset ℕ) (P : Forecast) (x : ℕ → ℕ) : ℕ :=
  (s.filter (mistake P x)).card

theorem errors_insert (s : Finset ℕ) (l : ℕ) (hl : l∉s) (P : Forecast) (x : ℕ → ℕ) :
    errors (insert l s) P x=errors s P x+if mistake P x l then 1 else 0 := by
  have absent : l∉s.filter (mistake P x) := fun h => hl (mem_filter.mp h).1
  by_cases h : mistake P x l <;> simp [errors,filter_insert,h,absent]

theorem history_eq {l : ℕ} {x y : ℕ → ℕ} (h : ∀ k, 2≤k → k<l → x k=y k) :
    history x l=history y l := by
  funext k
  by_cases a : 2≤k ∧ k<l <;> simp [history,a,h]

theorem errors_eq {s : Finset ℕ} (P : Forecast) {x y : ℕ → ℕ}
    (h : ∀ l∈s, 2≤l ∧ ∀ k, 2≤k → k≤l → x k=y k) :
    errors s P x=errors s P y := by
  apply congrArg card
  apply filter_congr
  intro l hl
  obtain ⟨low,eq⟩ := h l hl
  rw [mistake,mistake,eq l low le_rfl,history_eq (fun k a b => eq k a b.le)]

variable (K : Type*) [Field K] [Algebra ℚ K]
def counts (g : Aut K) (k : ℕ) := fixedGap K k g

theorem past_stable {l : ℕ} (n : LowerKernel K (Icc 2 (l-1))) (g : Aut K) {k : ℕ}
    (lo : 2≤k) (hi : k<l) : counts K (n.val*g) k=counts K g k :=
  stable_count K n g (mem_Icc.mpr ⟨lo,by omega⟩)

theorem forecast_stable (P : Forecast) (l : ℕ) (n : LowerKernel K (Icc 2 (l-1))) (g : Aut K) :
    P l (history (counts K (n.val*g)) l)=P l (history (counts K g) l) :=
  congrArg (P l) (history_eq fun _ => past_stable K n g)

theorem errors_stable (s : Finset ℕ) (P : Forecast) {l : ℕ} (small : ∀ k∈s, 2≤k ∧ k<l)
    (n : LowerKernel K (Icc 2 (l-1))) (g : Aut K) :
    errors s P (counts K (n.val*g))=errors s P (counts K g) := by
  apply errors_eq
  intro i hi
  exact ⟨(small i hi).1,fun k hk hki => past_stable K n g hk (hki.trans_lt (small i hi).2)⟩

#print axioms history
#print axioms errors_insert
#print axioms history_eq
#print axioms errors_eq
#print axioms forecast_stable
#print axioms errors_stable
end
end Erdos478.CollisionPatterns
