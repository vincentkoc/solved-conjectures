import Green53LocalizedPinChoices
import Green53FixedShiftWitnesses

/-! # Representing every difference using a localized rank condition -/

open scoped Pointwise

open Finset Green53BasisHoles Green53PairedComplements
namespace Green53GrowingShiftPairs
open scoped Classical

def bin_ranks {K n : ℕ} (M t u : ℕ) [NeZero M] (b : Fin K → Frame n) : Prop :=
  ∀ (o : Option (Fin K)) (f : Fin K → Fin M) (E : Finset (Fin n)), E.card≤u →
    relative_independence (readings (with_pair o b)) (layout_core o f E) t

theorem bin_witnesses {K n M r u t R : ℕ} [NeZero M] (orig : Fin K → Frame n)
    (c : Fin K → Cube n) (y : Cube n) (rank : bin_ranks M t u orig)
    (caps : orig∉collision_frames K (near_words n u)) (many : M*r≤u)
    (space : n/4+1 ≤ n-(n/2+K*(n/M+1)+u)) (rad : R<n/2)
    (budget : 4*K*(n-r).choose t < (n-R).choose t*2^t) :
    2^(n/4) ≤ (witnesses orig c y R).card := by
  classical
  obtain ⟨o,f,E,p,small,inside,hp⟩ := localized_pins orig y many caps
  let b := with_pair o orig
  let P := labelled_sites p
  let C := layout_core o f E
  let G := univ.filter fun i => some i≠o
  let v (z : Fin K × Fin n) : ZMod 2 :=
    if some z.1=o then target_word (c z.1) (orig z.1 y) z.2 else c z.1 z.2+1
  have a := rank o f E small
  have rest : P \ C=∅ := sdiff_eq_empty_iff_subset.mpr inside
  have cnt := physical_pair_count orig b c y C P v G
    (fun i hi => by simp [b,with_pair,(mem_filter.mp hi).2]) a (by simp [rest])
    (fun i hi => by rw [free_row_card,((hp i).2 (mem_filter.mp hi).2).2])
    (by
      intro i hi j hj
      have ne := (mem_filter.mp hi).2
      have hzero := ((hp i).2 ne).1 ((mem_labelled_sites p i j).mp hj)
      exact ⟨by simp [v,ne],(mem_filter.mp hzero).2⟩)
    (by
      intro x hx i hi
      have e : some i=o := by simpa [G] using hi
      have fixed : ∀ z∈P, readings b z x=v z := by simpa only [cylinder,mem_filter,mem_univ,true_and] using hx
      have h := target_distances (orig i x) (orig i y) (c i) (by
        intro j hj
        have mem := (mem_labelled_sites p i j).mpr (by rwa [(hp i).1 e])
        have step := fixed (i,j) mem
        change b i x j = _ at step
        simpa [b,with_pair,e,v] using step)
      exact ⟨rad.trans_le h.1,by rw [map_add]; exact rad.trans_le h.2⟩) budget
  rw [cylinder_count _ _ (relative_onto _ C P t a (by simp [rest]))] at cnt
  have len := (card_le_card inside).trans ((layout_core_card o f E).trans (Nat.add_le_add_left small _))
  have e := (Nat.pow_le_pow_right (by decide : 0<2) (space.trans (Nat.sub_le_sub_left len n))).trans cnt
  rw [pow_succ] at e
  omega

end Green53GrowingShiftPairs

#print axioms Green53GrowingShiftPairs.bin_ranks
#print axioms Green53GrowingShiftPairs.bin_witnesses
