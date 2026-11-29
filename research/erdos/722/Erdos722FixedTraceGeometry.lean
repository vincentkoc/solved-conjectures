import Erdos722LopsidedBlockImages

/-! External block labels for permutations fixing a prescribed point set. -/
namespace Erdos722.SubsystemPacking
open Finset Equiv
variable {X : Type*} [DecidableEq X]

abbrev FreePoints (U : Finset X) := {x : X // x∉U}

def freeBlock (U A : Finset X) : Finset (FreePoints U) := A.subtype (fun x => x∉U)

theorem freeBlock_card (U A : Finset X) : (freeBlock U A).card=A.card-(A∩U).card := by
  rw [freeBlock,card_subtype]
  have eq : A.filter (fun x => x∉U)=A\(A∩U) := by ext x; simp
  rw [eq,card_sdiff_of_subset inter_subset_left]

theorem freePoints_card [Fintype X] (U : Finset X) : Fintype.card (FreePoints U)=Fintype.card X-U.card := by
  classical
  simp [FreePoints,Fintype.card_subtype_compl]

theorem lift_free_fixed (U : Finset X) (g : Perm (FreePoints U)) (x : X) (hx : x∈U) :
    Perm.ofSubtype g x=x := Perm.ofSubtype_apply_of_not_mem _ (not_not.mpr hx)

theorem trace_of_hit {U A B : Finset X} (g : Perm (FreePoints U))
    (hit : A.map (Perm.ofSubtype g).toEmbedding=B) :
    A∩U=B∩U ∧ (freeBlock U A).map g.toEmbedding=freeBlock U B := by
  have mem (x : X) : x∈A ↔ Perm.ofSubtype g x∈B := by rw [←hit];simp
  constructor
  · ext x
    by_cases hx : x∈U
    · simpa [hx,lift_free_fixed U g x hx] using mem x
    · simp [hx]
  · ext x
    rw [mem_map_equiv]
    change (g.symm x∈A.subtype _) ↔ x∈B.subtype _
    simp only [mem_subtype]
    have on (z : FreePoints U) : Perm.ofSubtype g z.val=(g z).val :=
      Perm.ofSubtype_apply_of_mem (p:=fun x => x∉U) g z.property
    simpa only [on,apply_symm_apply] using mem (g.symm x).val

def traceFibre (D : Finset (Finset X)) (U R : Finset X) : Finset (Finset X) :=
  D.filter (fun A => A∩U=R)

theorem fibre_contains {D : Finset (Finset X)} {U R : Finset X} {A : Finset X}
    (h : A∈traceFibre D U R) : A∈D ∧ R⊆A := by
  obtain ⟨hA,eq⟩ := mem_filter.mp h
  exact ⟨hA,eq ▸ inter_subset_left⟩

#print axioms freeBlock_card
#print axioms freePoints_card
#print axioms lift_free_fixed
#print axioms trace_of_hit
end Erdos722.SubsystemPacking
