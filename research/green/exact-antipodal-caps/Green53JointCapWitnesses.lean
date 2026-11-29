import Green53CapPinBudgets
import Green53OptimalShiftPins

/-! # Many simultaneous representations under the individual cap inequalities -/

open scoped Pointwise

open Finset Green53BasisHoles Green53PairedComplements
namespace Green53ExactMedianCaps
open scoped Classical

theorem cap_witnesses {K n D r R t : ℕ} (orig : Fin K → Frame n) (c : Fin K → Cube n)
    (y : Cube n) (clean : clean_layout orig D r) (cap : ∀ i,2*(R+1)≤n+(zeros (orig i y)).card) (rank : K*(2*r)+t≤D)
    (budget : 4*K*(n-r).choose t < (n-R).choose t*2^t) :
    2^(n-(n/2+K*(2*r))) ≤ 2*(witnesses orig c y R).card := by
  classical
  obtain ⟨o,normal,near⟩ := choose_row orig y clean.2
  obtain ⟨p,hp⟩ := cap_pins orig y o normal
  let b := with_pair o orig
  let P := labelled_sites p
  let G := univ.filter fun i => some i≠o
  choose v hv using fun i => optimal_pins (c i) (orig i y)
  let u (z : Fin K × Fin n) : ZMod 2 :=
    if some z.1=o then v z.1 z.2 else c z.1 z.2+1
  have sizes := cap_pair_budget orig y o p (fun i => (hp i).1) near (fun i hi => ((hp i).2 hi).2)
  have a := clean.1 o
  have count := physical_pair_count orig b c y (core_at n o) P u G
    (fun i hi => by simp [b,with_pair,(mem_filter.mp hi).2]) a
    (Nat.le_trans (Nat.add_le_add_right sizes.1 t) rank)
    (fun i hi => by rw [free_row_card,((hp i).2 (mem_filter.mp hi).2).2])
    (by
      intro i hi j hj
      have e := (mem_filter.mp hi).2
      have hz := ((hp i).2 e).1 ((mem_labelled_sites p i j).mp hj)
      exact ⟨by simp [u,e],(mem_filter.mp hz).2⟩)
    (by
      intro x hx i hi
      have e : some i=o := by simpa [G] using hi
      have pins : ∀ z∈P, readings b z x=u z := by
        simpa only [cylinder,mem_filter,mem_univ,true_and] using hx
      have h := hv i (orig i x) (by
        intro j hj
        have hpij := (mem_labelled_sites p i j).mpr (by rwa [(hp i).1 e])
        have pin := pins (i,j) hpij
        change b i x j = _ at pin
        simpa [b,with_pair,e,u] using pin)
      have bound := cap i
      exact ⟨by omega,by rw [map_add]; omega⟩) budget
  have onto := relative_onto _ _ P D a (sizes.1.trans (by omega))
  rw [cylinder_count _ _ onto] at count
  exact (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left sizes.2 n)).trans count

end Green53ExactMedianCaps

#print axioms Green53ExactMedianCaps.cap_witnesses
