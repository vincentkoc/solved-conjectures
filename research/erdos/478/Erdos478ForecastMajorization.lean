import Erdos478ForecastOptimalStep
import Erdos478ForecastListProduct

/-! # Majorization for fully adaptive factorial-collision forecasts -/

namespace Erdos478.CollisionPatterns
open Finset Polynomial FrobeniusCounts FirstCollision BinaryGap
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι]
variable (K : Type*) [Field K] [Algebra ℚ K] [Normal ℚ K] [FiniteDimensional ℚ K]

private theorem empty_value (n : ℕ) : live n ≤ ForecastAtoms.best ∅ n := by
  cases n with
  | zero => simpa [live] using ForecastAtoms.best_nonneg ∅ 0
  | succ n =>
    have cert := ForecastAtoms.sum_le_best (s:=∅) (n:=n+1) (f:={∅})
      (by simp) (by simp)
    simpa [ForecastAtoms.atom,live] using cert

theorem continuation_bound (P : ι → Forecast) (s t : Finset ℕ)
    (good : ∀ l∈t, l.Prime ∧ broad l ∧ 3<l)
    (before : ∀ l∈t, ∀ k∈s, 2≤k ∧ k<l)
    (split : ∀ l∈t, ∀ i : ℕ, 2 ≤ i → i ≤ l → ((rationalGap i).map (algebraMap ℚ K)).Splits) :
    successMass K P (s∪t) ≤ uniform (Aut K) (fun g => ForecastAtoms.best t (population K P s g)) := by
  induction t using Finset.induction_on_min generalizing s with
  | empty =>
    rw [union_empty]
    exact uniform_mono (fun g => empty_value (population K P s g))
  | insert l t older ih =>
    have incl : t⊆insert l t := subset_insert ..
    obtain ⟨prime,b,h₃⟩ := good l (mem_insert_self ..)
    have fresh : l ∉ t := fun h => (older _ h).false
    have early (j) (hj : j∈t) (k) (hk : k∈insert l s) : 2≤k ∧ k<j := by
      rcases mem_insert.mp hk with rfl|h
      · exact ⟨prime.two_le,older _ hj⟩
      · exact before _ (incl hj) _ h
    have eq : s∪insert l t=insert l s∪t := by ext; simp [or_comm]
    rw [eq]
    exact (ih (insert l s) (fun j hj => good j (incl hj)) early (fun j hj => split j (incl hj))).trans
      (optimal_step K P s t prime b h₃ fresh (before l (mem_insert_self ..)) (split l (mem_insert_self ..)))

/-- No adaptive list can capture more than its number of largest product-law atoms. -/
theorem menu_majorization (P : ι → Forecast) (s : Finset ℕ)
    (good : ∀ l∈s, l.Prime ∧ broad l ∧ 3<l)
    (split : ∀ l∈s, ∀ i : ℕ, 2 ≤ i → i ≤ l → ((rationalGap i).map (algebraMap ℚ K)).Splits) :
    successMass K P s ≤ ForecastAtoms.best s (Fintype.card ι) := by
  have bd := continuation_bound K P ∅ s good (by simp) split
  have pop (g) : population K P ∅ g=Fintype.card ι := by simp [population,surviving,errors]
  simpa only [empty_union,pop,uniform_constant] using bd

#print axioms continuation_bound
#print axioms menu_majorization
end
end Erdos478.CollisionPatterns
