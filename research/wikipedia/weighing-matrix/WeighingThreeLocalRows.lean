import WeighingThreeSupports

/-! Local support constraints at a row with clean neighboring rows and columns. -/

set_option pp.fullNames true

namespace WeighingMatrix.ThreeStability

open Finset

variable {α : Type*} [DecidableEq α]

theorem pair_through {s : Finset α} {x : α} (hc : s.card=2) (hx : x∈s) :
    ∃ y,y≠x ∧ s={x,y} := by
  have h : (s.erase x).card=1 := by rw [card_erase_of_mem hx,hc]
  obtain ⟨y,he⟩ := card_eq_one.mp h
  have hy : y∈s.erase x := he ▸ mem_singleton_self _
  exact ⟨y,(mem_erase.mp hy).1,by rw [← insert_erase hx,he]⟩

theorem triple_through {s : Finset α} {x y : α} (hc : s.card=3) (hx : x∈s) (hy : y∈s) (hne : y≠x) :
    ∃ z,z≠x ∧ z≠y ∧ s={x,y,z} := by
  have hh : (s.erase x).card=2 := by rw [card_erase_of_mem hx,hc]
  obtain ⟨z,hz,he⟩ := pair_through hh (mem_erase.mpr ⟨hne,hy⟩)
  have hm : z∈s.erase x := he ▸ (by simp)
  exact ⟨z,(mem_erase.mp hm).1,hz,by rw [← insert_erase hx,he]⟩

theorem shared_last {a b c d e : α} (hbc : b≠c)
    (hd : d∉({a,b,c}:Finset α)) (he : e∉({a,b,c}:Finset α))
    (hc : (({a,b,d}:Finset α) ∩ {a,c,e}).card=2) : d=e := by
  by_contra hne
  have h : ({a,b,d}:Finset α) ∩ {a,c,e}={a} := by
    ext u
    simp only [mem_inter,mem_insert,mem_singleton] at *
    grind
  simp [h] at hc

variable {n : ℕ} {W : Square n}

theorem row_col {i j : Fin n} : i∈support W.transpose j ↔ j∈support W i := by
  simp only [mem_support,Matrix.transpose_apply]

def Pristine (W : Square n) (r : Fin n) := Clean W r ∧
  (∀ c∈support W r,Clean W.transpose c) ∧
  ∀ c∈support W r,∀ u∈support W.transpose c,Clean W u

theorem differing_third (ht : Ternary W) {r u a b c : Fin n} (hr : Clean W r)
    (hu : u≠r) (h : support W r={a,b,c}) (ha : a∈support W u)
    (hb : b∈support W u) : c∉support W u := by
  intro hc
  have hsub : support W r ⊆ support W u := by
    rw [h]
    simpa only [insert_subset_iff,singleton_subset_iff] using And.intro ha (And.intro hb hc)
  have hm : (support W r ∩ support W u).Nonempty := ⟨a,mem_inter.mpr ⟨by simp [h],ha⟩⟩
  have hi := intersection_two ht hr (Ne.symm hu) hm
  rw [inter_eq_left.mpr hsub,clean_card ht hr] at hi
  contradiction

theorem pair_row (ht : Ternary W) {r a b c : Fin n} (hr : Pristine W r)
    (hab : a≠b) (hh : support W r={a,b,c}) :
    ∃ u d,u≠r ∧ d∉({a,b,c}:Finset _) ∧ c∉support W u ∧ Clean W u ∧ support W u={a,b,d} := by
  have ha : a∈support W r := by simp [hh]
  have hb : b∈support W r := by simp [hh]
  have hm := mem_inter.mpr ⟨row_col.mpr ha,row_col.mpr hb⟩
  have hp := intersection_two (ternary_transpose ht) (hr.2.1 a ha) hab ⟨r,hm⟩
  obtain ⟨u,hur,he⟩ := pair_through hp hm
  have hu : u∈support W.transpose a ∩ support W.transpose b := by simp [he]
  obtain ⟨hua,hub⟩ := mem_inter.mp hu
  have huc := differing_third ht hr.1 hur hh (row_col.mp hua) (row_col.mp hub)
  have hclean := hr.2.2 a ha u hua
  obtain ⟨d,hda,hdb,hd⟩ := triple_through (clean_card ht hclean) (row_col.mp hua) (row_col.mp hub) (Ne.symm hab)
  have hdc : d≠c := by rintro rfl; exact huc (by simp [hd])
  exact ⟨u,d,hur,by simp [hda,hdb,hdc],huc,hclean,hd⟩

#print axioms WeighingMatrix.ThreeStability.pair_row

end WeighingMatrix.ThreeStability
