import Erdos722QuadraticCircleCounts

/-! Count circles through a specified pair directly from unique triples. -/
namespace Erdos722.CircleTestDistance
open Finset BlockRefinements
open scoped Classical
variable {V : Type*} [DecidableEq V] [Fintype V]

theorem pair_replication {q : ℕ} (large : 2≤q) (order : Fintype.card V=q^2+1)
    {D : Finset (Finset V)} (st : D.IsBlockDesign 3 (q+1)) {x y : V} (ne : x≠y) :
    (D.filter (fun B ↦ x∈B ∧ y∈B)).card=q+1 := by
  classical
  let P : Finset V := {x,y}
  have sizeP : P.card=2 := card_pair ne
  let S := D.filter (fun B ↦ x∈B ∧ y∈B)
  have sub {B : Finset V} (h : B∈S) : P⊆B := by
    obtain ⟨_,hx,hy⟩ := mem_filter.mp h
    exact insert_subset hx (singleton_subset_iff.mpr hy)
  have triple (z : V) (nz : z∉P) : (insert z P).card=3 := by rw [card_insert_of_notMem nz,sizeP]
  have cover : S.biUnion (fun B ↦ B\P)=univ\P := by
    ext z
    constructor
    · intro h
      obtain ⟨B,_,hz⟩ := mem_biUnion.mp h
      exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hz).2⟩
    · intro h
      have nz := (mem_sdiff.mp h).2
      obtain ⟨B,⟨hB,inc⟩,_⟩ := st.2 (insert z P) (triple z nz)
      have both : P⊆B := (subset_insert z P).trans inc
      have bz : z∈B := inc (mem_insert_self ..)
      exact mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨hB,both (mem_insert_self ..),both (mem_insert_of_mem (mem_singleton_self _))⟩,mem_sdiff.mpr ⟨bz,nz⟩⟩
  have sep : (S : Set (Finset V)).PairwiseDisjoint (fun B ↦ B\P) := by
    intro B hB C hC diff
    apply disjoint_left.mpr
    intro z bz cz
    have h := mem_sdiff.mp bz
    exact diff (unique_carrier st (triple z h.2).ge (mem_filter.mp hB).1 (mem_filter.mp hC).1
      (insert_subset h.1 (sub hB)) (insert_subset (mem_sdiff.mp cz).1 (sub hC)))
  have count := congrArg card cover
  rw [card_biUnion sep,card_sdiff_of_subset (subset_univ _),card_univ,sizeP,order] at count
  have each (B : Finset V) (hB : B∈S) : (B\P).card=q-1 := by
    rw [card_sdiff_of_subset (sub hB),st.1 B (mem_filter.mp hB).1,sizeP]
    omega
  rw [sum_congr rfl each,sum_const,nsmul_eq_mul,Nat.cast_id] at count
  change S.card=q+1
  apply Nat.eq_of_mul_eq_mul_right (show 0<q-1 by omega)
  rw [count]
  obtain ⟨j,rfl⟩ : ∃ j : ℕ,q=j+2 := ⟨q-2,by omega⟩
  have h : (j+2)^2+1=(j+2+1)*(j+1)+2 := by ring
  rw [h,Nat.add_sub_cancel]
  rfl

end Erdos722.CircleTestDistance

#print axioms Erdos722.CircleTestDistance.pair_replication
