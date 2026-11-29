import Mathlib

/-! # The largest atoms of the independent factorial-gap comparison law -/

namespace Erdos478.ForecastAtoms
open Finset
open scoped Classical
noncomputable section

def rate (l : ℕ) : ℝ := (l : ℝ)⁻¹

/-- Mass of exactly the marked positions in a finite product of binary laws. -/
def atom (s t : Finset ℕ) : ℝ :=
  ∏ l ∈ s, if l ∈ t then rate l else 1 - rate l

def menus (s : Finset ℕ) (n : ℕ) : Finset (Finset (Finset ℕ)) :=
  s.powerset.powerset.filter (fun f => f.card ≤ n)

theorem mem_menus {s : Finset ℕ} {n : ℕ} {f : Finset (Finset ℕ)} :
    f ∈ menus s n ↔ f ⊆ s.powerset ∧ f.card ≤ n := by simp [menus]

private theorem menus_nonempty (s : Finset ℕ) (n : ℕ) : (menus s n).Nonempty :=
  ⟨∅, mem_menus.mpr ⟨empty_subset _, by simp⟩⟩

/-- The largest total mass of at most n distinct binary words. -/
def best (s : Finset ℕ) (n : ℕ) : ℝ :=
  (menus s n).sup' (menus_nonempty s n) fun f => ∑ t ∈ f, atom s t

theorem sum_le_best {s : Finset ℕ} {n : ℕ} {f : Finset (Finset ℕ)}
    (hf : f ⊆ s.powerset) (size : f.card ≤ n) : (∑ t ∈ f, atom s t) ≤ best s n :=
  le_sup' (fun g => ∑ t ∈ g, atom s t) (mem_menus.mpr ⟨hf,size⟩)

theorem attains (s : Finset ℕ) (n : ℕ) :
    ∃ f ⊆ s.powerset, f.card ≤ n ∧ best s n = ∑ t ∈ f, atom s t := by
  obtain ⟨f,hf,eq⟩ := exists_mem_eq_sup' (menus_nonempty s n) (fun f => ∑ t ∈ f, atom s t)
  exact ⟨f,(mem_menus.mp hf).1,(mem_menus.mp hf).2,eq⟩

theorem best_nonneg (s : Finset ℕ) (n : ℕ) : 0 ≤ best s n := by
  simpa using (sum_le_best (s:=s) (n:=n) (f:=∅) (empty_subset _) (by simp))

theorem unmarked {s t : Finset ℕ} {l : ℕ} (hl : l ∉ s) (sub : t ⊆ s) :
    atom (insert l s) t = (1-rate l)*atom s t := by
  simp [atom,prod_insert hl,show l ∉ t from fun h => hl (sub h)]

theorem marked {s : Finset ℕ} (t : Finset ℕ) {l : ℕ} (hl : l ∉ s) :
    atom (insert l s) (insert l t) = rate l * atom s t := by
  simp only [atom,prod_insert hl,mem_insert_self,if_true]
  congr 1
  apply prod_congr rfl
  intro j hj
  simp [mem_insert,show j ≠ l from fun e => hl (e ▸ hj)]

#print axioms attains
#print axioms sum_le_best
#print axioms marked
end
end Erdos478.ForecastAtoms
