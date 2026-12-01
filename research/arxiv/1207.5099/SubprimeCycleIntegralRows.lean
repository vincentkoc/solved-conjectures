import SubprimeCyclePathWeights

/-! Clearing a common squarefree-in-the-positions denominator in a transfer row. -/

set_option pp.fullNames true

namespace Arxiv.«1207.5099».CycleHeight

def clearedMass {ι : Type*} [Fintype ι] (d : ι → ℕ) (l : List (Finset ι)) : ℕ :=
  (l.map fun u => (∏ i, d i) / (∏ i ∈ u, d i)).sum

theorem cast_clearedMass {ι : Type*} [Fintype ι] (d : ι → ℕ) (hd : ∀ i, 0 < d i)
    (l : List (Finset ι)) : (clearedMass d l : ℚ) = ((∏ i, d i : ℕ) : ℚ) * mass d l := by
  induction l with
  | nil => simp [clearedMass, mass]
  | cons a l ih =>
    have hdiv := Finset.prod_dvd_prod_of_subset a Finset.univ d (Finset.subset_univ _)
    have hpos := Finset.prod_pos (s:=a) (fun i _ => hd i)
    change (↑((∏ i, d i)/(∏ i ∈ a, d i) + clearedMass d l) : ℚ) =
      ((∏ i, d i : ℕ) : ℚ) * (weight d a + mass d l)
    rw [Nat.cast_add, Nat.cast_div hdiv (by exact_mod_cast hpos.ne'), ih, mul_add]
    simp [weight, div_eq_mul_inv]

theorem mass_pos_of_mem {ι : Type*} (d : ι → ℕ) (hd : ∀ i, 0 < d i)
    (l : List (Finset ι)) {u : Finset ι} (hu : u ∈ l) : 0 < mass d l := by
  have hn (a : Finset ι) : 0 < weight d a := by
    exact div_pos one_pos (by exact_mod_cast Finset.prod_pos (s:=a) (fun i _ => hd i))
  cases l with
  | nil => simp at hu
  | cons a l =>
    change 0 < weight d a + mass d l
    apply add_pos_of_pos_of_nonneg (hn a)
    apply List.sum_nonneg
    intro v hv
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hv
    exact (hn b).le

#print axioms Arxiv.«1207.5099».CycleHeight.cast_clearedMass
#print axioms Arxiv.«1207.5099».CycleHeight.mass_pos_of_mem

end Arxiv.«1207.5099».CycleHeight
