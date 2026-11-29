import Erdos478ForecastMajorization
import Erdos478ForecastAtomTails

/-! # Sharpness of the list comparison in the independent binary experiment -/

namespace Erdos478.ForecastAtoms
open Finset CollisionPatterns
open scoped Classical
noncomputable section

def wordCounts (t : Finset ℕ) (l : ℕ) : ℕ := if l∈t then 1 else 0
def wordScript (t : Finset ℕ) : Forecast := fun l _ => decide (l∈t)

private theorem word_answer (t : Finset ℕ) (l : ℕ) : decide (0<wordCounts t l)=decide (l∈t) := by
  by_cases h : l∈t <;> simp [wordCounts,h]

private theorem perfect_answer {s t : Finset ℕ} (P : Forecast) (perfect : errors s P (wordCounts t)=0)
    {l : ℕ} (hl : l∈s) : decide (l∈t)=P l (history (wordCounts t) l) := by
  have ne : ¬mistake P (wordCounts t) l := by
    intro h
    exact (card_pos.mpr ⟨l,mem_filter.mpr ⟨hl,h⟩⟩ : 0<errors s P (wordCounts t)).ne' perfect
  simp only [mistake,word_answer] at ne
  cases h : P l (history (wordCounts t) l) <;> cases e : decide (l∈t) <;> simp_all

/-- Two different independent words cannot both be perfect for a given adaptive script. -/
theorem unique_perfect_word {s t u : Finset ℕ} (ht : t⊆s) (hu : u⊆s) (P : Forecast)
    (a : errors s P (wordCounts t)=0) (b : errors s P (wordCounts u)=0) : t=u := by
  ext l
  induction l using Nat.strong_induction_on with
  | h l ih =>
    by_cases hl : l∈s
    · have eq : history (wordCounts t) l=history (wordCounts u) l :=
        history_eq (fun k _ small => by simp only [wordCounts,ih k small])
      have v := (perfect_answer P a hl).trans ((congrArg (P l) eq).trans (perfect_answer P b hl).symm)
      simpa only [decide_eq_decide] using v
    · exact iff_of_false (fun h => hl (ht h)) (fun h => hl (hu h))

private theorem script_perfect (s t : Finset ℕ) : errors s (wordScript t) (wordCounts t)=0 := by
  simp [errors,mistake,word_answer,wordScript]

def wordFamily {ι : Type*} (s : Finset ℕ) (P : ι → Forecast) : Finset (Finset ℕ) :=
  s.powerset.filter (fun t => ∃ i, errors s (P i) (wordCounts t)=0)

theorem word_mem {ι : Type*} {s t : Finset ℕ} {P : ι → Forecast} :
    t∈wordFamily s P ↔ t∈s.powerset ∧ ∃ i, errors s (P i) (wordCounts t)=0 := mem_filter

def wordMass {ι : Type*} (s : Finset ℕ) (P : ι → Forecast) : ℝ :=
  ∑ t∈wordFamily s P, atom s t

theorem word_mass_bound {ι : Type*} [Fintype ι] (s : Finset ℕ) (P : ι → Forecast) :
    wordMass s P ≤ best s (Fintype.card ι) := by
  let f := wordFamily s P
  have spec (t : f) := word_mem.mp t.prop
  choose index perfect using fun t : f => (spec t).2
  have inject : Function.Injective index := by
    intro t u eq
    apply Subtype.ext
    apply unique_perfect_word (mem_powerset.mp (spec t).1) (mem_powerset.mp (spec u).1) (P (index t)) (perfect t)
    rw [eq]
    exact perfect u
  apply sum_le_best (f:=f) (fun t ht => (word_mem.mp ht).1)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective index inject

/-- Some family of constant scripts of cardinality at most n attains the optimum. -/
theorem word_mass_attained (s : Finset ℕ) (n : ℕ) :
    ∃ f : Finset (Finset ℕ), f.card≤n ∧ wordMass s (fun t : f => wordScript t.val)=best s n := by
  obtain ⟨f,sub,size,eq⟩ := attains s n
  refine ⟨f,size,?_⟩
  have sets : wordFamily s (fun i : f => wordScript i.val)=f := by
    ext t
    constructor
    · intro h
      obtain ⟨ht,⟨i,perfect⟩⟩ := word_mem.mp h
      have same := unique_perfect_word (mem_powerset.mp ht) (mem_powerset.mp (sub i.prop)) (wordScript i.val) perfect (script_perfect s i.val)
      exact same ▸ i.prop
    · intro ht
      exact word_mem.mpr ⟨sub ht,⟨⟨t,ht⟩,script_perfect s t⟩⟩
  rw [wordMass,sets,eq]

#print axioms unique_perfect_word
#print axioms word_mass_bound
#print axioms word_mass_attained
end
end Erdos478.ForecastAtoms
