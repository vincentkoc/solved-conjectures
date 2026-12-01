import Green51InversePowerMissingDisplacements
import Green53TraceColourCoordinates
import Green53SmallAffineAvoidance

/-! # One affine hyperplane in all four sums of reciprocal-power colour classes -/

open scoped Pointwise

open Finset Filter Green51FibreBalance Green53TraceColours Green53MedianAffineBlocking
open scoped Classical BigOperators Pointwise

namespace Green53InversePowerPartitions

noncomputable def colour (j n : ℕ) (c : E n) (x : Cube (n+4)) : F :=
  Green51ReciprocalPowers.bit j c ((coordinates n).symm x)

def part (j n : ℕ) (c : E n) (i : Fin 2) : Set (Cube (n+4)) := {x | colour j n c x=i}

theorem partition (j n : ℕ) (c : E n) :
    (⋃ i,part j n c i)=Set.univ ∧ Pairwise (Function.onFun Disjoint (part j n c)) := by
  constructor
  · apply Set.eq_univ_of_forall
    intro x
    exact Set.mem_iUnion.mpr ⟨colour j n c x,rfl⟩
  · intro i k ne
    exact Set.disjoint_left.mpr (fun _ hi hk => ne (hi.symm.trans hk))

theorem cube_pair {j n : ℕ} {c : E n} (a b : Fin 2) {h : E n}
    (hit : h∈Green51ReciprocalPowers.cell j c a+Green51ReciprocalPowers.cell j c b) :
    coordinates n h∈part j n c a+part j n c b := by
  obtain ⟨u,hu,v,hv,rfl⟩ := Set.mem_add.mp hit
  apply Set.mem_add.mpr
  refine ⟨coordinates n u,?_,coordinates n v,?_,(map_add ..).symm⟩
  · simpa only [part,colour,Set.mem_setOf_eq,LinearEquiv.symm_apply_apply] using
      (show Green51ReciprocalPowers.bit j c u=a from hu)
  · simpa only [part,colour,Set.mem_setOf_eq,LinearEquiv.symm_apply_apply] using
      (show Green51ReciprocalPowers.bit j c v=b from hv)

theorem common_hyperplane {j : ℕ} (pos : 0 < j) (n : ℕ) {c : E n} (nonzero : c≠0)
    (size : 16*Green51ReciprocalPowers.cost j 0 ≤ 2^(n+4)-1)
    (room : 8*Green51ReciprocalPowers.cost j 1 ≤ n+4) :
    ∃ S : AffineSubspace F (Cube (n+4)), (S:Set (Cube (n+4))).Nonempty ∧
      Module.finrank F S.direction+1=n+4 ∧
      ∀ a b : Fin 2,(S:Set (Cube (n+4))) ⊆ part j n c a+part j n c b := by
  classical
  let _ : Fintype (E n) := Fintype.ofFinite _
  let bad := Green51ReciprocalPowers.missing j c
  let B := bad.map (coordinates n).toEquiv.toEmbedding
  have cap : B.card ≤ n+4 := by
    rw [Finset.card_map]
    exact (Green51ReciprocalPowers.missing_bound pos nonzero (by rwa [coord_card])).trans room
  have miss : ¬blocks 1 B := by
    intro hits
    have minimum := binary_blocking_lower (by omega : 1 ≤ n+4) B hits
    simp only [pow_one,Nat.reduceSub,one_mul] at minimum
    omega
  obtain ⟨S,ne,rank,away⟩ := flat_from_missing miss
  refine ⟨S,ne,rank,?_⟩
  intro a b x hx
  let h := (coordinates n).symm x
  have ok : h∉bad := by
    intro hh
    apply away x hx
    exact Finset.mem_map.mpr ⟨h,hh,(coordinates n).apply_symm_apply x⟩
  have good : h∈Green51ReciprocalPowers.cell j c a+Green51ReciprocalPowers.cell j c b := by
    by_contra absent
    exact ok (mem_filter.mpr ⟨mem_univ _,a,b,absent⟩)
  simpa only [h,LinearEquiv.apply_symm_apply] using cube_pair a b good

end Green53InversePowerPartitions

#print axioms Green53InversePowerPartitions.partition
#print axioms Green53InversePowerPartitions.cube_pair
#print axioms Green53InversePowerPartitions.common_hyperplane
