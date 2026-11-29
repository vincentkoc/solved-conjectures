import Green51RoundedAddressInputs

/-! # Coordinate rows and arbitrary exceptional rows in one address space -/

open scoped Pointwise

open Finset Green50Downsets Green51AddressPopularity Green51PopularLayers Green53ParityThreshold
open scoped Classical
namespace Green51MixedHamming

def plane {m : ℕ} (i : Fin m) : Finset (Cube m) := univ.filter fun x => x i=0

theorem plane_mass {m : ℕ} (i : Fin m) : 2*(plane i).card=2^m := by
  simpa only [plane,card_filter] using half_coordinate i

theorem plane_pairs {m : ℕ} (i : Fin m) (v : Cube m) :
    2*(representatives (plane i) v).card=if v i=0 then 2^m else 0 := by
  by_cases h : v i=0
  · have eq : representatives (plane i) v=plane i := by
      ext x; simp [representatives,plane,Pi.add_apply,h]
    rw [eq,plane_mass,if_pos h]
  · have eq : representatives (plane i) v=∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨a,b⟩ := mem_filter.mp hx
      exact h (by simpa [plane,Pi.add_apply,(mem_filter.mp a).2] using b)
    simp [eq,h]

noncomputable def table {m s : ℕ} (f : Cube s → Finset (Cube m)) : Finset (Cube m × Cube s) :=
  univ.filter fun p => p.1∈f p.2

theorem volume {m s : ℕ} (f : Cube s → Finset (Cube m)) :
    (table f).card=∑ y, (f y).card := by
  simp only [table,card_filter,Fintype.sum_prod_type]
  rw [sum_comm]; simp

theorem starts {m s : ℕ} (f : Cube s → Finset (Cube m)) (v : Cube m) :
    ((table f).filter fun p => (v,0)+p∈table f).card=∑ y, (representatives (f y) v).card := by
  simp only [table,filter_filter,mem_filter,mem_univ,true_and,Prod.fst_add,Prod.snd_add,
    zero_add,card_filter,Fintype.sum_prod_type]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  have eq : (univ.filter (fun x : Cube m => x∈f y ∧ v+x∈f y))=representatives (f y) v := by
    ext x; simp [representatives]
  simpa only [card_filter] using congrArg Finset.card eq

end Green51MixedHamming

#print axioms Green51MixedHamming.plane
#print axioms Green51MixedHamming.plane_mass
#print axioms Green51MixedHamming.plane_pairs
#print axioms Green51MixedHamming.table
#print axioms Green51MixedHamming.volume
#print axioms Green51MixedHamming.starts
