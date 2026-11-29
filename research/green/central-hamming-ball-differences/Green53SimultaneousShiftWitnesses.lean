import Green53ExceptionalShiftPins
import Green53FixedShiftWitnesses

/-! # Many simultaneous realizations of a difference outside central Hamming balls -/

open scoped Pointwise

open Finset Green53BasisHoles
namespace Green53PairedComplements
open scoped Classical

theorem shift_witnesses {K n D r R t : ℕ} (orig : Fin K → Frame n) (c : Fin K → Cube n)
    (y : Cube n) (clean : clean_layout orig D r) (rad : R<n/2) (rank : K*r+t≤D)
    (budget : 4*K*(n-r).choose t < (n-R).choose t*2^t) :
    2^(n-(n/2+K*r)) ≤ 2*(witnesses orig c y R).card := by
  classical
  obtain ⟨o,normal,near⟩ := choose_row orig y clean.2
  obtain ⟨p,hp⟩ := choose_pins orig y o normal
  let b := with_pair o orig
  let P := labelled_sites p
  let G := univ.filter fun i => some i≠o
  let u (z : Fin K × Fin n) : ZMod 2 :=
    if some z.1=o then target_word (c z.1) (orig z.1 y) z.2 else c z.1 z.2+1
  have sizes := pin_savings orig y o p (fun i => (hp i).1) near (fun i hi => ((hp i).2 hi).2)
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
      have h := target_distances (orig i x) (orig i y) (c i) (by
        intro j hj
        have hpij := (mem_labelled_sites p i j).mpr (by rwa [(hp i).1 e])
        have pin := pins (i,j) hpij
        change b i x j = _ at pin
        simpa [b,with_pair,e,u] using pin)
      exact ⟨rad.trans_le h.1,by rw [map_add]; exact rad.trans_le h.2⟩) budget
  have onto := relative_onto _ _ P D a (sizes.1.trans (by omega))
  rw [cylinder_count _ _ onto] at count
  exact (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left sizes.2 n)).trans count

end Green53PairedComplements

#print axioms Green53PairedComplements.shift_witnesses
