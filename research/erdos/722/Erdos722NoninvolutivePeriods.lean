import Erdos722PeriodicFreeBlocks

/-! Periods other than involutions on at most five free points. -/
namespace Erdos722.CyclicPacking
open Equiv Finset
open scoped Classical
noncomputable section
variable {N : ℕ} [NeZero N]

theorem full_order_mem_torsion {q : ℕ} (posq : 0<q) (A : Finset (ZMod N))
    (size : A.card=q) {d : ZMod N} (ord : addOrderOf d=q)
    (stable : A.map (turn (Equiv.refl _) d).toEmbedding=A) : A∈torsionRows q := by
  classical
  let e := Equiv.refl (ZMod N)
  have killed : q • d=0 := addOrderOf_dvd_iff_nsmul_eq_zero.mp (dvd_of_eq ord)
  obtain ⟨x,hx⟩ := card_pos.mp (size.symm ▸ posq)
  let a := q • x
  let R := torsionRow q a
  have fixR : R.map (turn e d).toEmbedding=R := by
    ext y
    constructor
    · intro hy
      obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      change q • (z+d)=a
      rw [nsmul_add,killed,add_zero]
      exact (mem_filter.mp hz).2
    · intro hy
      have h : q • y=a := (mem_filter.mp hy).2
      refine mem_map.mpr ⟨y-d,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
      · rw [smul_sub,h,killed,sub_zero]
      · change y-d+d=y
        exact sub_add_cancel ..
  have st : (A∩R).map (turn e d).toEmbedding=A∩R := by rw [map_inter,stable,fixR]
  have lo := order_dvd_invariant_card e d (A∩R) st
  rw [ord] at lo
  have pos : 0<(A∩R).card := card_pos.mpr ⟨x,mem_inter.mpr ⟨hx,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩⟩
  have sub : A⊆R := inter_eq_left.mp (eq_of_subset_of_card_le inter_subset_left (size ▸ Nat.le_of_dvd pos lo))
  have eq : A=R := eq_of_subset_of_card_le sub ((torsion_row_card_le posq a).trans_eq size.symm)
  exact mem_filter.mpr ⟨mem_image.mpr ⟨a,mem_univ _,eq.symm⟩,size⟩

theorem noninvolutive_periodic_sizes {A : Finset (ZMod N)} (non : A.Nonempty) (bound : A.card≤5)
    {d : ZMod N} (nz : 2 • d≠0) (stable : A.map (turn (Equiv.refl _) d).toEmbedding=A) :
    (A.card=3 ∨ A.card=4 ∨ A.card=5) ∧ A∈torsionRows A.card := by
  have dv := order_dvd_invariant_card (Equiv.refl _) d A stable
  have pos := card_pos.mpr non
  have n2 : ¬addOrderOf d∣2 := fun h => nz (addOrderOf_dvd_iff_nsmul_eq_zero.mp h)
  have le := (Nat.le_of_dvd pos dv).trans bound
  have ans : (A.card=3 ∨ A.card=4 ∨ A.card=5) ∧ addOrderOf d=A.card := by
    generalize ho : addOrderOf d=o at *
    interval_cases o <;> omega
  exact ⟨ans.1,full_order_mem_torsion pos A rfl ans.2 stable⟩

open SubsystemPacking BlockRefinements
variable {v : ℕ} {U : Finset (Fin v)}

theorem detect_noninvolutive_block {D : Finset (Finset (Fin v))} (des : D.IsBlockDesign 2 5)
    (e : FreePoints U ≃ ZMod N) {g : Perm (ZMod N)} {d : ZMod N} (nz : 2 • d≠0)
    {B : Finset (Fin v)} (hd : B∈D) (out : ¬B⊆U)
    (hit : translateMatch (markedCoordinates e B) (markedCoordinates e B) (turn (Equiv.refl _) d) g) :
    g∈(periodicBlockHits D e 3 ∪ periodicBlockHits D e 4) ∪ periodicBlockHits D e 5 := by
  let A := (markedCoordinates e B).map g.toEmbedding
  have sz : A.card=(B \ U).card := (card_map _).trans (marked_coordinates_card e B)
  have non : A.Nonempty := by
    obtain ⟨x,hx,hU⟩ := not_subset.mp out
    exact card_pos.mp (sz.symm ▸ card_pos.mpr ⟨x,mem_sdiff.mpr ⟨hx,hU⟩⟩)
  have lim : A.card≤5 := sz ▸ (card_le_card sdiff_subset).trans_eq (des.1 B hd)
  have event {q : ℕ} (equal : A.card=q) (member : A∈torsionRows q) : g∈periodicBlockHits D e q :=
    mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨hd,sz.symm.trans equal⟩,mem_filter.mpr ⟨mem_univ _,member⟩⟩
  obtain ⟨h,torsion⟩ := noninvolutive_periodic_sizes non lim nz hit
  rcases h with h|h|h
  · exact mem_union_left _ (mem_union_left _ (event h (h ▸ torsion)))
  · exact mem_union_left _ (mem_union_right _ (event h (h ▸ torsion)))
  · exact mem_union_right _ (event h (h ▸ torsion))

#print axioms detect_noninvolutive_block
#print axioms full_order_mem_torsion
#print axioms noninvolutive_periodic_sizes
end
end Erdos722.CyclicPacking
