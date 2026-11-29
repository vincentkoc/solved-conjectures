import Green53ShiftedRowAgreements

/-! # Coordinate sets with independently chosen pins in each basis -/

open scoped Pointwise

open Finset Green53BasisHoles
namespace Green53PairedComplements

def labelled_sites {K n : ℕ} (p : Fin K → Finset (Fin n)) : Finset (Fin K × Fin n) :=
  univ.filter fun z => z.2∈p z.1

@[simp] theorem mem_labelled_sites {K n : ℕ} (p : Fin K → Finset (Fin n)) (i : Fin K) (j : Fin n) :
    (i,j)∈labelled_sites p ↔ j∈p i := by simp [labelled_sites]

theorem sites_card {K n : ℕ} (p : Fin K → Finset (Fin n)) :
    (labelled_sites p).card = ∑ i, (p i).card := by
  classical
  calc
    _ = ∑ z : Fin K × Fin n, if z.2∈p z.1 then 1 else 0 := by simp [←sum_filter,labelled_sites]
    _ = _ := by rw [Fintype.sum_prod_type]; simp [←sum_filter]

theorem sites_sdiff {K n : ℕ} (p c : Fin K → Finset (Fin n)) :
    labelled_sites p \ labelled_sites c = labelled_sites (fun i => p i \ c i) := by
  ext ⟨i,j⟩
  simp

theorem free_row_card {K n : ℕ} (p : Fin K → Finset (Fin n)) (i : Fin K) :
    (free_row (labelled_sites p) i).card = n-(p i).card := by
  have row : free_row (labelled_sites p) i = {i} ×ˢ (p i)ᶜ := by
    ext ⟨i',j⟩
    simp only [free_row,mem_sdiff,mem_product,mem_singleton,mem_univ,and_true,mem_labelled_sites,mem_compl]
    constructor <;> rintro ⟨rfl,h⟩ <;> exact ⟨rfl,h⟩
  simp [row,card_compl]

end Green53PairedComplements

#print axioms Green53PairedComplements.labelled_sites
#print axioms Green53PairedComplements.mem_labelled_sites
#print axioms Green53PairedComplements.sites_card
#print axioms Green53PairedComplements.sites_sdiff
#print axioms Green53PairedComplements.free_row_card
