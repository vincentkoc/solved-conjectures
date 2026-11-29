import Erdos722PointCharacterSubgroups
import Erdos722SingleEditCharacterKernels
import Erdos722NecessaryMotionCharacter

/-! # Exact intersections and one-edit point groups at a maximal Steiner filling -/
namespace Erdos722.IndexTwoMotions
open Equiv Finset QuadCompletion QuadSwitch FourPoint LatinFillings PathTransport MaximalMotions EditSpectrum RigidityDistance
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

theorem one_edit_points (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d))
    {m : Datum d} (nz : m≠0) (simple : Simple m) : ∃ b : AllFillings d,
      (changed (cosets g u) b).card=1 ∧ automorphisms (design d hd b)=cutGroup g m := by
  obtain ⟨b,dist,cut⟩ := one_edit_kernel hd g u nz simple
  refine ⟨b,dist,?_⟩
  ext p
  constructor
  · intro h
    obtain ⟨t,rfl⟩ := all_labelled_shifts hd b h
    obtain ⟨v,ok,rfl⟩ := (cut t).mp ((labelledShift_mem hd b t).mp h)
    exact ⟨v,ok,rfl⟩
  · rintro ⟨v,ok,rfl⟩
    exact (labelledShift_mem ..).mpr ((cut _).mpr ⟨v,ok,rfl⟩)

theorem intersection_iff (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d))
    {m : Datum d} (nz : m≠0) : (∃ b : AllFillings d,
      automorphisms (design d hd (cosets g u)) ⊓ automorphisms (design d hd b)=cutGroup g m) ↔ Simple m := by
  constructor
  · rintro ⟨b,eq⟩
    apply necessary_character hd g u b nz
    intro v
    have h := (centre_points hd g u _).mpr ⟨v,rfl⟩
    have both : pointMap g v∈automorphisms (design d hd b) ↔
        pointMap g v∈automorphisms (design d hd (cosets g u)) ⊓ automorphisms (design d hd b) :=
      ⟨fun hb => ⟨h,hb⟩,fun hb => hb.2⟩
    exact (labelledShift_mem hd b (field g v)).symm.trans (both.trans (eq ▸ pointMap_cut g m v))
  · intro ok
    obtain ⟨b,_,eq⟩ := one_edit_points hd g u nz ok
    exact ⟨b,by rw [eq,inf_eq_right.mpr (cut_le hd g u m)]⟩

def allCuts (g : Gauge d) := ((univ : Finset (Datum d)).erase 0).image (cutGroup g)

def reachableCuts (g : Gauge d) :=
  ((univ : Finset (Datum d)).filter fun m => m≠0 ∧ Simple m).image (cutGroup g)

theorem allCuts_spec (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d))
    (K : Subgroup (Perm (Fin (4*2^d)))) : K∈allCuts g ↔
      K≤automorphisms (design d hd (cosets g u)) ∧ K.relIndex (automorphisms (design d hd (cosets g u)))=2 := by
  simp only [allCuts,mem_image,mem_erase,mem_univ,and_true]
  constructor
  · rintro ⟨m,nz,rfl⟩
    exact ⟨cut_le hd g u m,cut_index hd g u nz⟩
  · exact fun h => all_index_two hd g u K h.1 h.2

theorem reachable_spec (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d))
    (K : Subgroup (Perm (Fin (4*2^d)))) : K∈reachableCuts g ↔ K∈allCuts g ∧ ∃ b : AllFillings d,
      automorphisms (design d hd (cosets g u)) ⊓ automorphisms (design d hd b)=K := by
  simp only [reachableCuts,allCuts,mem_image,mem_filter,mem_erase,mem_univ,true_and,and_true]
  constructor
  · rintro ⟨m,⟨nz,ok⟩,rfl⟩
    exact ⟨⟨m,nz,rfl⟩,(intersection_iff hd g u nz).mpr ok⟩
  · rintro ⟨⟨m,nz,rfl⟩,b,eq⟩
    exact ⟨m,⟨nz,(intersection_iff hd g u nz).mp ⟨b,eq⟩⟩,rfl⟩

theorem reachable_one_edit (hd : 3≤d) (g : Gauge d) (u : BlockOffsets (cubeRule d))
    (K : Subgroup (Perm (Fin (4*2^d)))) : K∈reachableCuts g ↔ K∈allCuts g ∧ ∃ b : AllFillings d,
      (changed (cosets g u) b).card=1 ∧ automorphisms (design d hd b)=K := by
  constructor
  · rintro h
    obtain ⟨m,hm,rfl⟩ := mem_image.mp h
    obtain ⟨nz,ok⟩ := (mem_filter.mp hm).2
    exact ⟨(allCuts_spec hd g u _).mpr ⟨cut_le hd g u m,cut_index hd g u nz⟩,one_edit_points hd g u nz ok⟩
  · rintro ⟨hk,b,_,rfl⟩
    apply (reachable_spec hd g u _).mpr
    exact ⟨hk,b,inf_eq_right.mpr ((allCuts_spec hd g u _).mp hk).1⟩

theorem point_cut_counts (g : Gauge d) :
    (allCuts g).card=4^(d+1)-1 ∧ (reachableCuts g).card=3*(2^(d+1)-1) := by
  simp only [allCuts,reachableCuts,card_image_of_injective _ (cut_injective g),simple_count]
  simp [Datum,Fibre,pow_succ]

#print axioms one_edit_points
#print axioms intersection_iff
#print axioms reachable_one_edit
#print axioms point_cut_counts
end
end Erdos722.IndexTwoMotions
