import SubprimeCycleTrace

/-! A zero divisor denotes a zero reciprocal in a lower bound for the return equation. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».ThreeRun

open CycleHeight

def Below (a b : ℕ) : Prop := a = 0 ∨ 0 < b ∧ b ≤ a

theorem weight_le {ι : Type*} {a b : ι → ℕ} (h : ∀ i, Below (a i) (b i))
    (u : Finset ι) : weight a u ≤ weight b u := by
  classical
  by_cases hz : ∃ i ∈ u, a i = 0
  · obtain ⟨i,hi,z⟩ := hz
    have hu := Finset.prod_eq_zero hi z
    simp only [weight,hu,Nat.cast_zero,div_zero]
    positivity
  · have hb (i : ι) (hi : i ∈ u) := (h i).resolve_left (fun z => hz ⟨i,hi,z⟩)
    have hlo : 0 < ∏ i ∈ u, b i := Finset.prod_pos (fun i hi => (hb i hi).1)
    have hle : ∏ i ∈ u, b i ≤ ∏ i ∈ u, a i := Finset.prod_le_prod'
      (fun i hi => (hb i hi).2)
    exact one_div_le_one_div_of_le (by exact_mod_cast hlo) (by exact_mod_cast hle)

theorem mass_le {ι : Type*} {a b : ι → ℕ} (h : ∀ i, Below (a i) (b i))
    (us : List (Finset ι)) : mass a us ≤ mass b us := by
  induction us with
  | nil => simp [mass]
  | cons u us ih =>
    exact add_le_add (weight_le h u) ih

theorem mass_lt_of_zero {ι : Type*} [DecidableEq ι] {a b : ι → ℕ}
    (h : ∀ i, Below (a i) (b i)) (hb : ∀ i, 0 < b i)
    {us : List (Finset ι)} {u : Finset ι} (hu : u ∈ us)
    {i : ι} (hi : i ∈ u) (hz : a i = 0) : mass a us < mass b us := by
  have hw : weight a u < weight b u := by
    have z := Finset.prod_eq_zero hi hz
    have pos := Finset.prod_pos (s:=u) (fun j _ => hb j)
    simp only [weight,z,Nat.cast_zero,div_zero]
    exact one_div_pos.mpr (by exact_mod_cast pos)
  induction us with
  | nil => simp at hu
  | cons x xs ih =>
    rcases List.mem_cons.mp hu with rfl | hx
    · exact add_lt_add_of_lt_of_le hw (mass_le h xs)
    · exact add_lt_add_of_le_of_lt (weight_le h x) (ih hx)

theorem strict_lower {ι : Type*} [DecidableEq ι] {s : List ι} (hs : 2 ≤ s.length)
    {a b : ι → ℕ} (h : ∀ i, Below (a i) (b i)) (hb : ∀ i, 0 < b i)
    {i : ι} (hi : i ∈ s) (hz : a i = 0) :
    mass a (closedPaths s) < mass b (closedPaths s) := by
  obtain ⟨u,hu,hit⟩ := closedPaths_cover hs hi
  exact mass_lt_of_zero h hb hu hit hz

end Arxiv.«1207.5099».ThreeRun

#print axioms Arxiv.«1207.5099».ThreeRun.mass_le
#print axioms Arxiv.«1207.5099».ThreeRun.strict_lower
