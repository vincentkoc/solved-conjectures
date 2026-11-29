import Erdos722MaximumFaceOrbits

/-! The sharp marked-face orbit follows from a safe labelling with every
nonzero difference usable, regardless of how the labelling was found. -/
namespace Erdos722.CyclicPacking
open Finset Equiv SubsystemPacking RefinementPacking
open scoped Classical
noncomputable section

theorem maximum_orbit_from_face_labelling {v t k : ℕ} {D : DesignFamily v}
    (design : D.IsBlockDesign t k) {A : Finset (Fin v)} (inD : A∈D) {x : Fin v} (inA : x∈A)
    (e : FreePoints (A.erase x) ≃ ZMod (v-(A.erase x).card)) (safe : Safe D (A.erase x) t e)
    (good : ∀ d : ZMod (v-(A.erase x).card),d≠0 → GoodShift D (A.erase x) t d) :
    MaximumFaceOrbit D (A.erase x) t k := by
  classical
  let U := A.erase x
  let N := v-U.card
  have ak := design.1 A inD
  have posA := card_pos.mpr (show A.Nonempty from ⟨x,inA⟩)
  have cap : A.card≤v := by simpa only [Fintype.card_fin] using card_le_univ A
  have uk : U.card=k-1 := by dsimp [U];rw [card_erase_of_mem inA,ak]
  have npos : 0<N := by dsimp [N];omega
  let : NeZero N := ⟨npos.ne'⟩
  have ext : ¬A⊆U := fun sub => (notMem_erase x A) (sub inA)
  let R := (univ : Finset (ZMod N))
  obtain ⟨size,pack⟩ := selected_orbit design safe ⟨A,inD,ext⟩ R (mem_univ _) (by
    intro a _ b _ ne
    exact good _ (sub_ne_zero.mpr ne))
  let W := R.image (copyAt D U e)
  have count : W.card=N := size.trans (by simp [R,N,U])
  have empty : inside D U=∅ := filter_eq_empty_iff.mpr (by
    intro B hB sub
    have le := card_le_card sub
    have sz := design.1 B hB
    omega)
  refine ⟨e,W,count,pack,?_,?_,fun _ => by simp [W,R,U],?_⟩
  · intro H hH J hJ ne
    exact disjoint_iff_inter_eq_empty.mpr ((pack.exact_inter _ hH _ hJ ne).trans empty)
  · intro H hH
    obtain ⟨g,fixed,rfl⟩ := pack.labelled _ hH
    have xu : x∉U := notMem_erase _ _
    have out : g x∉U := fun hit => xu (g.injective (fixed _ hit) ▸ hit)
    refine ⟨g x,out,mem_map.mpr ⟨A,inD,?_⟩⟩
    change A.map g.toEmbedding=insert (g x) U
    have onU : U.map g.toEmbedding=U := by
      rw [map_eq_image]
      exact (image_congr (g:=id) fun y hy => fixed y hy).trans image_id
    calc
      _=(insert x U).map g.toEmbedding := congrArg (fun T : Finset (Fin v) => T.map g.toEmbedding)
        (insert_erase inA).symm
      _=_ := by rw [map_insert,onU];rfl
  · intro V disj covers
    exact (face_completion_bound U V disj covers).trans_eq count.symm

#print axioms maximum_orbit_from_face_labelling
end
end Erdos722.CyclicPacking
