import Erdos722CyclicFreeLabellings
import Erdos722FixedSubsystemPacking

/-! Distinct usable shifts intersect in precisely the blocks inside the
marked point set. Each shift is a power of one permutation. -/
namespace Erdos722.CyclicPacking
open Equiv Finset SubsystemPacking RefinementPacking
open scoped Classical
noncomputable section
variable {v N k : ℕ}

def pointTurn (U : Finset (Fin v)) (e : FreePoints U ≃ ZMod N) (z : ZMod N) : Perm (Fin v) :=
  Perm.ofSubtype (turn e z)

def copyAt (D : DesignFamily v) (U : Finset (Fin v)) (e : FreePoints U ≃ ZMod N) (z : ZMod N) :=
  relabel (pointTurn U e z) D

theorem pointTurn_power (U : Finset (Fin v)) (e : FreePoints U ≃ ZMod N) (n : ℕ) :
    (pointTurn U e 1)^n=pointTurn U e n := by
  rw [pointTurn,←map_pow,turn_power];rfl

theorem pointTurn_fixed (U : Finset (Fin v)) (e : FreePoints U ≃ ZMod N) (z : ZMod N)
    {x : Fin v} (hx : x∈U) : pointTurn U e z x=x := lift_free_fixed _ _ _ hx

def Safe (D : DesignFamily v) (U : Finset (Fin v)) (k : ℕ) (e : FreePoints U ≃ ZMod N) : Prop :=
  ∀ d : ZMod N,GoodShift D U k d → ∀ A∈D,∀ B∈D,¬A⊆U → A∩U=B∩U →
    (freeBlock U A).map (turn e d).toEmbedding≠freeBlock U B

private theorem block_add (U A : Finset (Fin v)) (e : FreePoints U ≃ ZMod N) (a b : ZMod N) :
    (A.map (pointTurn U e a).toEmbedding).map (pointTurn U e b).toEmbedding =
      A.map (pointTurn U e (a+b)).toEmbedding := by
  rw [map_map]
  congr 1
  apply Function.Embedding.ext
  intro x
  change (pointTurn U e b*pointTurn U e a) x=pointTurn U e (a+b) x
  rw [pointTurn,pointTurn,←map_mul,turn_mul,add_comm b a];rfl

private theorem internal_of_equal {D : DesignFamily v} {U : Finset (Fin v)} {e : FreePoints U ≃ ZMod N}
    (safe : Safe D U k e) {a b : ZMod N} (order : GoodShift D U k (a-b)) {A B : Finset (Fin v)}
    (hA : A∈D) (hB : B∈D)
    (same : A.map (pointTurn U e a).toEmbedding=B.map (pointTurn U e b).toEmbedding) : A⊆U := by
  have hit : A.map (pointTurn U e (a-b)).toEmbedding=B := by
    apply map_injective (pointTurn U e b).toEmbedding
    rwa [block_add,sub_add_cancel]
  obtain ⟨tr,onFree⟩ := trace_of_hit (turn e (a-b)) hit
  by_contra outside
  exact safe _ order _ hA _ hB outside tr onFree

private theorem fixed_block (U A : Finset (Fin v)) (e : FreePoints U ≃ ZMod N) (z : ZMod N)
    (sub : A⊆U) : A.map (pointTurn U e z).toEmbedding=A := by
  rw [map_eq_image]
  exact (image_congr (g:=id) fun x hx => pointTurn_fixed U e z (sub hx)).trans image_id

theorem copy_inter {D : DesignFamily v} {U : Finset (Fin v)} {e : FreePoints U ≃ ZMod N}
    (safe : Safe D U k e) {a b : ZMod N} (order : GoodShift D U k (a-b)) :
    copyAt D U e a∩copyAt D U e b=inside D U := by
  ext C
  constructor
  · intro h
    obtain ⟨A,hA,ac⟩ := mem_map.mp (mem_inter.mp h).1
    obtain ⟨B,hB,bc⟩ := mem_map.mp (mem_inter.mp h).2
    have sub := internal_of_equal safe order hA hB (ac.trans bc.symm)
    have eq : C=A := ac.symm.trans (fixed_block U A e a sub)
    exact eq ▸ mem_filter.mpr ⟨hA,sub⟩
  · intro h
    obtain ⟨inD,sub⟩ := mem_filter.mp h
    have mem (z : ZMod N) : C∈copyAt D U e z := mem_map.mpr ⟨C,inD,fixed_block U C e z sub⟩
    exact mem_inter.mpr ⟨mem _,mem _⟩

theorem copy_ne {D : DesignFamily v} {U : Finset (Fin v)} {e : FreePoints U ≃ ZMod N}
    (safe : Safe D U k e) {a b : ZMod N} (order : GoodShift D U k (a-b)) (ext : ∃ A∈D,¬A⊆U) :
    copyAt D U e a≠copyAt D U e b := by
  intro eq
  obtain ⟨A,hA,out⟩ := ext
  have mem : A.map (pointTurn U e a).toEmbedding∈copyAt D U e a := mem_map.mpr ⟨A,hA,rfl⟩
  rw [eq] at mem
  obtain ⟨B,hB,hit⟩ := mem_map.mp mem
  exact out (internal_of_equal safe order hA hB hit.symm)

#print axioms pointTurn_power
#print axioms copy_inter
#print axioms copy_ne
end
end Erdos722.CyclicPacking
