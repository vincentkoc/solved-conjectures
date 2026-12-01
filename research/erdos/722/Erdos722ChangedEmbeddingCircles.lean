import Erdos722PointDiscrepancyLoss
import Erdos722SeparatedCircleSwaps

/-! An injection differing from a full embedding at s source points fails
every block with exactly one changed point. The two-point bound is attained. -/
namespace Erdos722.CircleTestDistance
open Finset BlockRefinements
open scoped Classical
variable {V W : Type*} [DecidableEq V] [DecidableEq W] [Fintype V]

theorem changed_embedding_bound {D : Finset (Finset V)} {C : Finset (Finset W)} {q k : ℕ}
    (source : D.IsBlockDesign 3 (q+1)) (target : C.IsBlockDesign 3 k) (large : 2<q) (order : Fintype.card V=q^2+1)
    (u f : V ↪ W) (full : ∀ B∈D,B.map f∈C) (S : Finset V) (diff : ∀ x,x∈S ↔ u x≠f x) :
    S.card*((q+1)*(q+1-S.card))≤(D.filter (fun B ↦ B.map u∉C)).card := by
  classical
  apply (many_isolated source (by omega) order S).trans
  apply card_le_card
  intro B hB
  obtain ⟨x,hx,hB⟩ := mem_biUnion.mp hB
  obtain ⟨bd,xb,only⟩ := mem_filter.mp hB
  refine mem_filter.mpr ⟨bd,?_⟩
  intro good
  let A := B.erase x
  have agree (z : V) (hz : z∈A) : u z=f z := by
    by_contra ne
    obtain ⟨zx,zb⟩ := mem_erase.mp hz
    exact zx (only z ((diff z).mpr ne) zb)
  have common : A.map f⊆B.map u := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
    exact (agree z hz) ▸ (mem_map_of_mem u (mem_erase.mp hz).2)
  have size : 3≤(A.map f).card := by rw [card_map,show A.card=B.card-1 from card_erase_of_mem xb,source.1 B bd];omega
  have same := unique_carrier target size good (full B bd) common (map_subset_map.mpr (erase_subset ..))
  have inside : u x∈B.map f := same ▸ (mem_map_of_mem u xb)
  obtain ⟨y,yb,eq⟩ := mem_map.mp inside
  by_cases yx : y=x
  · exact ((diff x).mp hx) (yx ▸ eq.symm)
  · have unchanged := agree y (mem_erase.mpr ⟨yx,yb⟩)
    exact yx (u.injective (unchanged.trans eq))

end Erdos722.CircleTestDistance

#print axioms Erdos722.CircleTestDistance.changed_embedding_bound
