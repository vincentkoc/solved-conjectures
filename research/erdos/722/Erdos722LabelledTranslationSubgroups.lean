import Erdos722AffineBlockRestriction

/-! # The common embedding of all path-filling motions into labelled point permutations -/
namespace Erdos722.IndexTwoMotions
open Equiv Finset QuadCompletion QuadSwitch FourPoint LatinFillings PathTransport MaximalMotions EditSpectrum
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

def labelledShift (t : Cube d → Fibre) : Perm (Fin (4*2^d)) :=
  (fourLabels d).permCongr (pointForm 1 1 t)

theorem labelledShift_injective : Function.Injective (labelledShift (d:=d)) := by
  intro t u eq
  have same := (fourLabels d).permCongr.injective eq
  funext i
  have e := congrArg Prod.snd (Equiv.congr_fun same (i,0))
  exact add_left_cancel (show move 1 0+t i=move 1 0+u i from e)

theorem labelledShift_mem (hd : 3≤d) (b : AllFillings d) (t : Cube d → Fibre) :
    labelledShift t∈automorphisms (design d hd b) ↔ t∈motionGroup hd b := by
  rw [mem_motionGroup]
  let e := automorphismRelabel (fourLabels d) (system d hd b).blocks
  constructor
  · intro h
    let f : automorphisms (design d hd b) := ⟨_,h⟩
    have back : (e.symm f).val=pointForm 1 1 t :=
      (fourLabels d).permCongr.symm_apply_apply _
    change pointForm 1 1 t∈automorphisms (system d hd b).blocks
    rw [←back]
    exact (e.symm f).prop
  · intro h
    exact (e ⟨_,h⟩).prop

theorem all_labelled_shifts (hd : 3≤d) (b : AllFillings d) {p : Perm (Fin (4*2^d))}
    (hp : p∈automorphisms (design d hd b)) : ∃ t,p=labelledShift t := by
  let e := automorphismRelabel (fourLabels d) (system d hd b).blocks
  let f : automorphisms (design d hd b) := ⟨p,hp⟩
  have large : 7≤(2^d-4)+4 := by
    have bound := Nat.pow_le_pow_right (by decide : 0<2) hd
    omega
  obtain ⟨t,eq⟩ := all_path_isomorphisms (pathLabels d (by omega)) large
    (full_compatible d (pathArray d hd) b) (full_compatible d (pathArray d hd) b)
    (path_hypotheses d hd) (e.symm f).prop
  refine ⟨t,?_⟩
  exact (congrArg Subtype.val (e.apply_symm_apply f)).symm.trans
    (congrArg (fourLabels d).permCongr eq)

def pointMap (g : Gauge d) (v : Datum d) := labelledShift (field g v)

theorem pointMap_injective (g : Gauge d) : Function.Injective (pointMap g) :=
  labelledShift_injective.comp (field_injective g)

theorem centre_points (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d)) (p : Perm (Fin (4*2^d))) :
    p∈automorphisms (design d hd (cosets g u)) ↔ ∃ v,pointMap g v=p := by
  constructor
  · intro h
    obtain ⟨t,rfl⟩ := all_labelled_shifts hd _ h
    obtain ⟨v,rfl⟩ := (field_range g u hd t).mp ((labelledShift_mem ..).mp h)
    exact ⟨v,rfl⟩
  · rintro ⟨v,rfl⟩
    exact (labelledShift_mem ..).mpr ((field_range g u hd _).mpr ⟨v,rfl⟩)

#print axioms labelledShift_mem
#print axioms all_labelled_shifts
#print axioms centre_points
end
end Erdos722.IndexTwoMotions
