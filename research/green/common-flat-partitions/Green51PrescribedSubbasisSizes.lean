import Green51PrescribedCellSizes
import Green51SmallColourClasses
import Green51SparseDeletionCost

/-! # Completing reliable cells to a partition with prescribed sizes -/

open scoped Pointwise

open Finset Green50Downsets Green51SparseReliability
open scoped Classical Pointwise
namespace Green51ColouredSubbases

theorem survives_enlargement {n t : ℕ} {C K D : Finset (Cube n)} (h : C⊆K)
    (stable : survives C D t) : survives K D t := by
  intro B _ cost
  have inc : C\(C∩B) ⊆ K\B := by
    intro x hx
    obtain ⟨hc,hb⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨h hc,fun h' => hb (mem_inter.mpr ⟨hc,h'⟩)⟩
  have ok := stable (C∩B) inter_subset_left ((card_le_card inc).trans cost)
  intro z hz
  obtain ⟨x,hx,y,hy,he⟩ := mem_add.mp (ok hz)
  exact mem_add.mpr ⟨x,(mem_inter.mp hx).2,y,(mem_inter.mp hy).2,he⟩

theorem prescribe_cells {n L t : ℕ} {A D : Finset (Cube n)} (hL : 0<L)
    {C : Fin (2*L) → Finset (Cube n)} (full : univ.biUnion C=A)
    (dis : Pairwise fun i j => Disjoint (C i) (C j)) (stable : ∀ i,survives (C i) D t)
    (q : Fin L → ℕ) (total : ∑ i,q i=A.card) (floor : ∀ i,A.card/L≤q i) :
    ∃ K : Fin L → Finset (Cube n),univ.biUnion K=A ∧
      Pairwise (fun i j => Disjoint (K i) (K j)) ∧ ∀ i,(K i).card=q i ∧ survives (K i) D t := by
  classical
  have sz : ∑ i,(C i).card = A.card := by
    rw [←full,card_biUnion];exact fun i _ j _ h => dis h
  obtain ⟨e,small⟩ := small_classes hL _ sz
  have inside (i : Fin L) : C (e i)⊆A := fun x hx => full ▸ mem_biUnion.mpr ⟨e i,mem_univ _,hx⟩
  obtain ⟨K,uni,sep,keep⟩ := complete_cells A (fun i => C (e i)) q inside
    (fun _ _ h => dis (e.injective.ne h)) (fun i => (small i).trans (floor i)) total
  exact ⟨K,uni,sep,fun i => ⟨(keep i).2,survives_enlargement (keep i).1 (stable _)⟩⟩

end Green51ColouredSubbases

#print axioms Green51ColouredSubbases.survives_enlargement
#print axioms Green51ColouredSubbases.prescribe_cells
