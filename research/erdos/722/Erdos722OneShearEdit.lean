import Erdos722ThreeSiteLatinShears
import Erdos722ForbiddenPointGroupPairs

/-! # One edited block realizes a full labelled group of index four -/
namespace Erdos722.IndexFourMotions
open Equiv Finset QuadCompletion QuadSwitch FourPoint LatinFillings PathTransport MaximalMotions EditSpectrum
  IndexTwoMotions RigidityDistance
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

theorem exterior (hd : 3≤d) (B : Block d) : ∃ o : Cube d,o∉B.val := by
  by_contra! full
  have all := eq_univ_of_forall full
  have size := (cubeRule d).isBlockDesign.1 _ B.prop
  rw [all,card_univ] at size
  have eight : 8≤Fintype.card (Cube d) := by
    simpa [Cube] using Nat.pow_le_pow_right (by decide : 0<2) hd
  omega

theorem one_shear_edit (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) (B : Block d) :
    ∃ b : AllFillings d,(changed (cosets g u) b).card=1 ∧
      automorphisms (design d hd b)=jointCut g (blockPair B) := by
  let b := EditSpectrum.interpolate g u {B} (fun _ => shearCube)
  obtain ⟨o,ho⟩ := exterior hd B
  have clear : ∀ D∈({B} : Finset (Block d)),o∉D.val := by simpa only [mem_singleton,forall_eq] using ho
  have keep (t : Cube d → Fibre) : t∈motionGroup hd b ↔
      t∈motionGroup hd (cosets g u) ∧ fixedBy (readBlock g B t) shearCube := by
    simpa only [b,mem_singleton,forall_eq] using interpolated_motions (hd:=hd) g u {B} o clear (fun _ => shearCube) t
  have trace (v : Datum d) : field g v∈motionGroup hd b ↔ blockPair B v=0 := by
    have inside := (field_range g u hd _).mpr ⟨v,rfl⟩
    rw [keep,and_iff_right inside,fixed_period (read_sum_zero inside B),read_field,shear_period]
    rfl
  have eq : automorphisms (design d hd b)=jointCut g (blockPair B) := by
    ext p
    constructor
    · intro h
      obtain ⟨t,rfl⟩ := all_labelled_shifts hd b h
      have preserve := (labelledShift_mem ..).mp h
      obtain ⟨v,rfl⟩ := (field_range g u hd t).mp ((keep t).mp preserve).1
      exact ⟨v,(trace v).mp preserve,rfl⟩
    · rintro ⟨v,z,rfl⟩
      exact (labelledShift_mem ..).mpr ((trace v).mpr z)
  have le := card_le_card (changed_interpolate g u {B} (fun _ => shearCube))
  change (changed (cosets g u) b).card≤({B} : Finset _).card at le
  rw [card_singleton] at le
  have ne : b≠cosets g u := by
    intro same
    have idx := joint_index hd g u _ (block_onto B)
    rw [←eq,same,Subgroup.relIndex_self] at idx
    contradiction
  have pos : (changed (cosets g u) b).Nonempty := by
    by_contra! empty
    apply ne
    funext D
    by_contra diff
    have h := mem_changed.mpr (Ne.symm diff)
    simp only [empty,notMem_empty] at h
  have := card_pos.mpr pos
  exact ⟨b,by omega,eq⟩

#print axioms one_shear_edit
end
end Erdos722.IndexFourMotions
