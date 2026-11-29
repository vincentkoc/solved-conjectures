import Erdos722GreedyFreeCaps
import Erdos722CyclicCopies

/-! If no three free vertices lie in a common block, every half-turn
fixes the block through one of its two-point orbits. -/
namespace Erdos722.CyclicPacking
open Finset Equiv SubsystemPacking RefinementPacking
open scoped Classical
noncomputable section

theorem even_cap_fixed_block {v N : ℕ} {D : DesignFamily v} (des : D.IsBlockDesign 2 5)
    (U : Finset (Fin v)) (cap : PairCap D (univ \ U)) (two : 2≤N) (even : Even N)
    (e : FreePoints U ≃ ZMod N) :
    ∃ d : ZMod N,d≠0 ∧ d+d=0 ∧ ∃ B∈D,¬B⊆U ∧ B.map (pointTurn U e d).toEmbedding=B := by
  let : NeZero N := ⟨by omega⟩
  obtain ⟨m,hm⟩ := even
  let d : ZMod N := m
  have nz : d≠0 := by
    intro eq
    have h := congrArg ZMod.val eq
    change (m : ZMod N).val=(0 : ZMod N).val at h
    rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_zero] at h
    omega
  have twice : d+d=0 := by
    change (m:ZMod N)+(m:ZMod N)=0
    rw [←Nat.cast_add,←hm,ZMod.natCast_self]
  let y := e.symm 0
  let z := e.symm d
  have ne : y.val≠z.val := fun h => nz (e.symm.injective (Subtype.ext h)).symm
  let T : Finset (Fin v) := {y.val,z.val}
  have sz : T.card=2 := by simp [T,ne]
  obtain ⟨B,⟨mem,inside⟩,_⟩ := des.2 T sz
  have byz : y.val∈B ∧ z.val∈B := ⟨inside (by simp [T]),inside (by simp [T])⟩
  have subset : T⊆B∩(univ \ U) := by
    intro x hx
    refine mem_inter.mpr ⟨inside hx,mem_sdiff.mpr ⟨mem_univ _,?_⟩⟩
    rcases (show x=y.val ∨ x=z.val by simpa [T] using hx) with rfl|rfl
    · exact y.property
    · exact z.property
  have eq : T=B∩(univ \ U) := eq_of_subset_of_card_le subset (sz.symm ▸ cap B mem)
  have yz : pointTurn U e d y.val=z.val := by
    rw [pointTurn,Equiv.Perm.ofSubtype_apply_coe,turn_apply]
    simp [y,z]
  have zy : pointTurn U e d z.val=y.val := by
    rw [pointTurn,Equiv.Perm.ofSubtype_apply_coe,turn_apply]
    simp [y,z,twice]
  refine ⟨d,nz,twice,B,mem,fun sub => y.property (sub byz.1),eq_of_subset_of_card_le ?_ (by simp)⟩
  intro w hw
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hw
  by_cases fixed : x∈U
  · change pointTurn U e d x∈B
    rwa [pointTurn_fixed U e d fixed]
  · have hT : x∈T := eq ▸ mem_inter.mpr ⟨hx,mem_sdiff.mpr ⟨mem_univ _,fixed⟩⟩
    rcases (show x=y.val ∨ x=z.val by simpa [T] using hT) with rfl|rfl
    · exact yz.symm ▸ byz.2
    · exact zy.symm ▸ byz.1

#print axioms even_cap_fixed_block
end
end Erdos722.CyclicPacking
