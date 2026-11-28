import Erdos722LocalTranslationRestrictions

/-! # Closure of the entire labelled filling space under fibre translations -/
namespace Erdos722.PathTransport
open Equiv Finset QuadCompletion QuadSwitch FourPoint LatinFillings
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec

private theorem base_mem {I : Type*} [Fintype I] [DecidableEq I] (Q : Rule I)
    {i j k : I} (ij : i≠j) (ik : i≠k) (jk : j≠k) : baseQuad Q i j k ∈ Q.blocks := by
  have size : ({i,j,k}:Finset I).card=3 := card_triple_eq_three_iff.mpr ⟨ij,ik,jk⟩
  obtain ⟨B,⟨hb,sub⟩,_⟩ := Q.isBlockDesign.2 _ size
  have inside := ((Q.mem_blocks _).mp hb).2 i (sub (by simp)) j (sub (by simp)) k (sub (by simp))
  have quad : (baseQuad Q i j k).card=4 := by
    rw [baseQuad,card_insert_of_notMem (Q.fresh ij ik jk),size]
  have eq : baseQuad Q i j k=B := eq_of_subset_of_card_le (insert_subset inside sub)
    (by rw [quad,Q.isBlockDesign.1 B hb])
  rwa [eq]

def translateFill {d : ℕ} (a : AllFillings d) (t : Cube d → Fibre) : AllFillings d :=
  fun B => relabel (a B) (fun j => (symbols.symm.trans (Equiv.addRight (localShift t B j))).trans symbols)

theorem translated_blocks {d : ℕ} (M : Matching (Cube d)) (a : AllFillings d) (t : Cube d → Fibre) :
    (pointForm 1 1 t).finsetCongr.finsetCongr (fullRule d M a).blocks=(fullRule d M (translateFill a t)).blocks := by
  let Q := cubeRule d
  let P := fourRule Q M
  let e : Perm (Cube d × Fibre) := pointForm 1 1 t
  have point (z : Cube d × Fibre) : e z=movePoint (fun i => Equiv.addRight (t i)) z := by
    change (z.1,move 1 z.2+t z.1)=_
    rw [move_one]; rfl
  apply blocks_of_completion
  intro x y z
  change e _ = (fullRule d M _).complete (e x) (e y) (e z)
  simp only [point]
  apply patch_transport Q P P (fullLaws d a) (fullLaws d (translateFill a t)) Q.isBlockDesign.1
    (fourRule_compatible Q M).project (fourRule_compatible Q M).project (fun i => Equiv.addRight (t i))
  · intro B f hf
    let c (j : Symbol) := (symbols.symm.trans (Equiv.addRight (localShift t B j))).trans symbols
    have m := (graph_relabel (a B) c (fun j => symbols (f (siteOrder d B j).val))).mpr hf
    have vals : (fun j => c j (symbols (f (siteOrder d B j).val)))=
        (fun j => symbols (f (siteOrder d B j).val+t (siteOrder d B j).val)) := by
      funext j
      change symbols (symbols.symm (symbols _)+_)=_
      rw [symbols.symm_apply_apply]
      rfl
    rw [vals] at m
    exact m
  · rintro ⟨i,x⟩ ⟨j,y⟩ ⟨k,z⟩ off
    change baseQuad Q i j k∉Q.blocks at off
    have rep : i=j ∨ i=k ∨ j=k := by
      by_contra! distinct
      exact off (base_mem Q distinct.1 distinct.2.1 distinct.2.2)
    have shift : t (Q.complete i j k)=t i+t j+t k := by
      rcases rep with rfl|rfl|rfl
      · rw [Q.repeated,fibre_double,zero_add]
      · rw [Q.swap₂,Q.repeated,add_comm (t i) (t j),add_assoc,fibre_double,add_zero]
      · rw [Q.swap₁,Q.swap₂,Q.repeated,add_assoc,fibre_double,add_zero]
    refine Prod.ext (by rfl) ?_
    change fourth M i j k x y z+t (Q.complete i j k)=fourth M i j k (x+t i) (y+t j) (z+t k)
    rw [translate_fourth,shift]

#print axioms translateFill
#print axioms translated_blocks
end
end Erdos722.PathTransport
