import Erdos722PairCircleReplication

/-! A point swap fails precisely the blocks that separate the two points.
On any inversive-plane parameter set its weight is exactly twice q²−1. -/
namespace Erdos722.CircleTestDistance
open Finset BlockRefinements OffPencil
open scoped Classical
variable {V : Type*} [DecidableEq V]

theorem swap_preserved {B : Finset V} {x y : V} (same : x∈B ↔ y∈B) :
    B.map (Equiv.swap x y).toEmbedding=B := by
  ext z
  rw [mem_map_equiv,Equiv.symm_swap]
  by_cases zx : z=x
  · simpa only [zx,Equiv.swap_apply_left] using same.symm
  by_cases zy : z=y
  · simpa only [zy,Equiv.swap_apply_right] using same
  rw [Equiv.swap_apply_of_ne_of_ne zx zy]

theorem swap_separated {D : Finset (Finset V)} {q : ℕ} (st : D.IsBlockDesign 3 (q+1)) (large : 2<q)
    {B : Finset V} (hB : B∈D) {x y : V} (hx : x∈B) (ny : y∉B) :
    B.map (Equiv.swap x y).toEmbedding∉D := by
  intro good
  have size : 3≤(B.erase x).card := by rw [card_erase_of_mem hx,st.1 B hB];omega
  have inc : B.erase x⊆B.map (Equiv.swap x y).toEmbedding := by
    intro z hz
    obtain ⟨zx,hz⟩ := mem_erase.mp hz
    have zy : z≠y := fun eq ↦ ny (eq ▸ hz)
    simpa only [mem_map_equiv,Equiv.symm_swap,Equiv.swap_apply_of_ne_of_ne zx zy] using hz
  have eq := unique_carrier st size hB good (erase_subset ..) inc
  have hy : y∈B.map (Equiv.swap x y).toEmbedding := by simpa only [mem_map_equiv,Equiv.symm_swap,Equiv.swap_apply_right] using hx
  exact ny (eq.symm ▸ hy)

theorem swap_good_iff {D : Finset (Finset V)} {q : ℕ} (st : D.IsBlockDesign 3 (q+1)) (large : 2<q)
    {B : Finset V} (hB : B∈D) (x y : V) : B.map (Equiv.swap x y).toEmbedding∈D ↔ (x∈B ↔ y∈B) := by
  refine ⟨fun good ↦ ⟨fun hx ↦ ?_,fun hy ↦ ?_⟩,fun h ↦ (swap_preserved h).symm ▸ hB⟩
  · by_contra ny
    exact swap_separated st large hB hx ny good
  · by_contra nx
    exact swap_separated st large hB hy nx ((Equiv.swap_comm x y) ▸ good)

variable [Fintype V]

theorem directional_separation {D : Finset (Finset V)} {q : ℕ} (st : D.IsBlockDesign 3 (q+1)) (large : 2≤q)
    (order : Fintype.card V=q^2+1) {x y : V} (ne : x≠y) :
    (D.filter (fun B ↦ x∈B ∧ y∉B)).card+(q+1)=q*(q+1) := by
  classical
  have p := (quadratic_design_counts large order D st x).2.1
  have both := pair_replication large order st ne
  let P := D.filter (fun B ↦ x∈B)
  have sum := card_filter_add_card_filter_not (s:=P) (fun B ↦ y∈B)
  simp only [P,filter_filter] at sum
  omega

theorem swap_failure_count {D : Finset (Finset V)} {q : ℕ} (st : D.IsBlockDesign 3 (q+1)) (large : 2<q)
    (order : Fintype.card V=q^2+1) {x y : V} (ne : x≠y) :
    (D.filter (fun B ↦ B.map (Equiv.swap x y).toEmbedding∉D)).card=2*(q^2-1) := by
  classical
  let A := D.filter (fun B ↦ x∈B ∧ y∉B)
  let C := D.filter (fun B ↦ y∈B ∧ x∉B)
  have eq : D.filter (fun B ↦ B.map (Equiv.swap x y).toEmbedding∉D)=A∪C := by
    ext B
    by_cases hB : B∈D
    · simp only [A,C,mem_filter,mem_union,hB,true_and,swap_good_iff st large hB]
      tauto
    · simp [A,C,hB]
  have dis : Disjoint A C := disjoint_left.mpr fun B ha hc ↦ (mem_filter.mp ha).2.2 (mem_filter.mp hc).2.1
  rw [eq,card_union_of_disjoint dis]
  have a : A.card+(q+1)=q*(q+1) := directional_separation st (by omega) order ne
  have b : C.card+(q+1)=q*(q+1) := directional_separation st (by omega) order ne.symm
  have pos : 0<q^2 := by positivity
  have id : q*(q+1)=q^2+q := by ring
  omega

end Erdos722.CircleTestDistance

#print axioms Erdos722.CircleTestDistance.swap_preserved
#print axioms Erdos722.CircleTestDistance.swap_separated
#print axioms Erdos722.CircleTestDistance.swap_good_iff
#print axioms Erdos722.CircleTestDistance.directional_separation
#print axioms Erdos722.CircleTestDistance.swap_failure_count
